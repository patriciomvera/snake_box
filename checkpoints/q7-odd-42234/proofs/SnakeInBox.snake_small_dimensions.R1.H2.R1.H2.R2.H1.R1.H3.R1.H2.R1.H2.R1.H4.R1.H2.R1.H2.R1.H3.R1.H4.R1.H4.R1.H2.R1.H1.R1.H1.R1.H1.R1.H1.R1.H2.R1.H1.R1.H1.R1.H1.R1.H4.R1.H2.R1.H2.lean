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
private def s2471068 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 945866985711370435) (lf 9371950412022486253726)) (node (node (lf 385041) (lf 1187845) (lf 385041) (lf 385041)) (lf 7315234853) (lf 13893214411) (lf 132506789404841)) (node (node (lf 14429659287) (lf 12080783412) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 6107586579) (lf 69826438291503)) (node (node (lf 14832345237) (lf 125357748158536) (lf 14832345237) (lf 14832345237)) (lf 4094124077) (lf 51133398278171) (lf 141304224653501))) (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774371) (lf 8412634141899923931268) (lf 1153043564894748832)) (node (node (lf 139273) (lf 14630821978) (lf 139273) (lf 139273)) (lf 7449485359) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 101715094462613) (lf 16644186232) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 14564237461) (lf 17114718415)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 990912328639266970) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (lf 26391030841352) (lf 127007486173379) (lf 59380406452260)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 7449747535) (lf 62129722662957)) (node (node (lf 10404224882845128286226) (lf 139648178307096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 119311441649815) (lf 132507192074449)) (node (node (lf 10805813401) (lf 139654620758136) (lf 10805813401) (lf 10805813401)) (lf 8523341855) (lf 139103053766813) (lf 1157564759124410608))) (node (node (node (lf 630789) (lf 3228003) (lf 630789) (lf 630789)) (lf 102815948431523) (lf 110514274869385) (lf 56631426072614)) (node (node (lf 10537312403) (lf 15301927012) (lf 10537312403) (lf 10537312403)) (lf 1080961229026328720) (lf 1712209) (lf 16980484269)) (node (node (lf 1946378261) (lf 126455917625396) (lf 1946378261) (lf 1946378261)) (lf 270248416591036442) (lf 136903762043081) (lf 1720498)) (node (lf 55528088969251) (lf 4161241120) (lf 12913148743045081579550) (lf 3260685)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (lf 8412526040113556504708) (lf 55530505183301) (lf 17248805081)) (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 14698537163) (lf 136905372803301)) (node (node (lf 7895918115861830975622) (lf 13422960712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661720085) (lf 1728659) (lf 16175194343)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 423388398255423514) (lf 140754468700348))) (node (node (node (lf 303109) (lf 3178801) (lf 303109) (lf 303109)) (lf 11745419427) (lf 47834058006599) (lf 6778806307)) (node (node (lf 1187977) (lf 15436128358) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 14832738507) (lf 16040960203)) (node (node (lf 101715631349909) (lf 17046839422) (lf 101715631349909) (lf 101715631349909)) (lf 12416606359) (lf 120960776290452) (lf 9372026984762097385646)) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 68725718605853) (lf 140754602934462))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 14161207443) (lf 11275395112) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 7449862223) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 999917878962176198) (lf 141303419347121)) (node (lf 2885984291) (lf 12819325103) (lf 16980353229) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3342701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452195) (lf 128106595131529) (lf 130857454854342)) (node (node (lf 12147957909) (lf 16107233392) (lf 12147957909) (lf 12147957909)) (lf 3557187603) (lf 12396716465226540220432) (lf 139104396091597)) (node (node (lf 6241394717) (lf 139650057355316) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 2040025) (lf 141303956054201)) (node (lf 55528894308389) (lf 4765294659) (lf 14967070879) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 125907571876035) (lf 17248788689)) (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 5436448843) (lf 136904835899561)) (node (node (lf 18143619768329) (lf 14630920282) (lf 18143619768329) (lf 18143619768329)) (lf 29140413874196) (lf 14698569923) (lf 140203907735783)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 4094074925) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3277107) (lf 1351813) (lf 1351813)) (lf 8486285992611741450374) (lf 56630687948871) (lf 1876069)) (node (node (lf 1204243) (lf 16644087928) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 15906513101) (lf 15973843146)) (node (node (lf 7969822190145161576596) (lf 109961363914776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819161239) (lf 1761367) (lf 62129722499121)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913244) (lf 1810651) (lf 17249067261))) (node (node (node (lf 6198790635083801870468) (lf 3342673) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 44535120453641) (lf 129757741613220)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 16040730831) (lf 16175177957)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 999917328870719638) (lf 8892402629997261095088)) (node (lf 11208532131) (lf 140200551866527) (lf 1826911) (lf 3285391))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 16174948557) (lf 9298240007367613317292)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 16711884953) (lf 136904768684216)) (node (lf 88255274414894044026257412) (lf 5033746499) (lf 17114587343) (lf 3326223)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (lf 10847144904496058220550) (lf 13758963909) (lf 1153043565163249872)) (node (node (lf 1695903) (lf 13422862408) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 6241787981) (lf 132506789159081)) (node (node (lf 17593863946248) (lf 15436226662) (lf 17593863946248) (lf 17593863946248)) (lf 103916265447573) (lf 14564352149) (lf 140203907735727)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 8389107741) (lf 120410684874907) (lf 69826371108926))) (node (node (node (lf 188423) (lf 3326271) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 118211393167559) (lf 59380406698052)) (node (node (lf 3422740499) (lf 17046741118) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 8707854109071898132676) (lf 15973564586)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 101167016493206) (lf 51682885648406) (lf 62129655382064)) (node (node (lf 2214830105) (lf 136355548954736) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 14832853197) (lf 141304224751857))) (node (node (node (lf 368657) (lf 3277149) (lf 368657) (lf 368657)) (lf 1400875) (lf 43985364631560) (lf 61029808365607)) (node (node (lf 10182836931262867980292) (lf 14362402902) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849709) (lf 14966972615) (lf 16980484325)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 14564384921) (lf 811059)) (node (lf 12013887651) (lf 4228358177) (lf 69825364451407) (lf 3227913))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 50033081278531) (lf 128108608659657)) (node (node (lf 10256777031044682629126) (lf 10201735192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1532083) (lf 6107619411) (lf 62129856897071)) (node (node (lf 10805813397) (lf 138550948364346) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 136903761928345) (lf 8389492796)) (node (lf 125905692565667) (lf 14161584323) (lf 122610245099679) (lf 3211543))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 1613893) (lf 14967087313)) (node (node (lf 647185) (lf 1089553) (lf 647185) (lf 647185)) (lf 7315365933) (lf 13758980291) (lf 136904835915977)) (node (node (lf 10671546515) (lf 12482723857) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 1761491) (lf 13503521126143398363182)) (node (node (lf 14832607389) (lf 126457259802696) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 423388948615282762) (lf 141304224522429))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (lf 11745435815) (lf 1630279) (lf 1153042465383121056)) (node (node (lf 270353) (lf 15301640197) (lf 270353) (lf 270353)) (lf 3154468903) (lf 3984911095072614334532) (lf 9150634525732254580904)) (node (node (lf 119307817394327) (lf 16912449553) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 14832672917) (lf 17114718383)) (node (node (lf 12819112095) (lf 138553095848026) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 999919527894007962) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (lf 26391030824968) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 12013707411) (lf 10200743943) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 7449731147) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622837) (lf 122609976631447) (lf 141303419347177)) (node (node (lf 725166411895472272) (lf 139654889193596) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705583) (lf 1810637) (lf 3162371))) (node (node (node (lf 368669) (lf 3178861) (lf 368669) (lf 368669)) (lf 11611234467) (lf 128107132035271) (lf 60480052314150)) (node (node (lf 12147925139) (lf 15435874311) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 62127843434569) (lf 139104396091621)) (node (node (lf 6241361947) (lf 131953475846196) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 119311441666201) (lf 2039929)) (node (lf 55528894275619) (lf 4161142816) (lf 14967070935) (lf 3293453)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (lf 8412526040113757855876) (lf 11953832472922519257092) (lf 14967054497)) (node (node (lf 1302673) (lf 11274616837) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 14698504387) (lf 132506789388489)) (node (node (lf 1253401) (lf 14362001425) (lf 1253401) (lf 1253401)) (lf 270245118056103956) (lf 14698602707) (lf 17114734831)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 122610379350219) (lf 139104060407996))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (lf 127005338427555) (lf 56630151028807) (lf 6913024067)) (node (node (lf 1319057) (lf 16107044869) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 15906480331) (lf 16040960171)) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (lf 12819308711) (lf 118761350267028) (lf 1974385)) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 1567303803656044572) (lf 1153061708313116862))) (node (node (node (lf 79790579942186610048679940) (lf 3342667) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 8486466157489704943750) (lf 129757943210180)) (node (node (lf 12013756563) (lf 12080021511) (lf 12013756563) (lf 12013756563)) (lf 7583703087) (lf 14027448523) (lf 13429734148748914294828)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 999917878962176150) (lf 141303419314385)) (node (lf 3422855203) (lf 12819325087) (lf 16980353181) (lf 3227907))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (lf 12550791339) (lf 8560262142083443769540) (lf 130857454854310)) (node (node (lf 12147990677) (lf 16643981319) (lf 12147990677) (lf 12147990677)) (lf 3959840803) (lf 14027448521) (lf 139104396091565)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 1777817) (lf 140754200363224)) (node (lf 55528894341157) (lf 5033730115) (lf 14967038159) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 13758931139) (lf 17248788641)) (node (node (lf 1433735) (lf 12482723845) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 5167996997) (lf 128108474212521)) (node (node (lf 18143619751945) (lf 15301640209) (lf 18143619751945) (lf 18143619751945)) (lf 32988905898004) (lf 14698569875) (lf 132507192058063)) (node (node (lf 4228112411) (lf 131955757547606) (lf 4228112411) (lf 4228112411)) (lf 4094074909) (lf 122610245066955) (lf 8523726942))) (node (node (node (lf 1613957) (lf 3309875) (lf 1613957) (lf 1613957)) (lf 1384489) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 1543675923) (lf 16912449541) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 14832738501) (lf 15973843114)) (node (node (lf 7969822186296669536392) (lf 117657945423896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096216887446) (lf 47834326425623) (lf 62129789829200)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 14832853197) (lf 141304358969585))) (node (node (node (lf 7379382255801213173892) (lf 3178845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 29138736029715) (lf 13422362631) (lf 29138736029715) (lf 29138736029715)) (lf 7583703081) (lf 13893198023) (lf 16980517101)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424494424216) (lf 1777879) (lf 9445818464107209818288)) (node (lf 11476967587) (lf 17114325167) (lf 52232909938767) (lf 3293443))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 47830836387863) (lf 17046683655) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 16174948553) (lf 1957999)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 16711885001) (lf 2072701)) (node (lf 99517145063587) (lf 3615931174303144902723) (lf 17114587295) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 1335443) (lf 1335443)) (lf 10847144907794593103878) (lf 125907840344261) (lf 999920078052524192)) (node (node (lf 1695919) (lf 14362001413) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 7315529805) (lf 136904835670185)) (node (node (lf 17593863929864) (lf 16107044881) (lf 17593863929864) (lf 17593863929864)) (lf 103915996881045) (lf 14832787653) (lf 17114718439)) (node (node (lf 6375858207) (lf 125358956118106) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 999920078253867210) (lf 69826371108926))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (lf 216195324652584968) (lf 127007486189767) (lf 59380406698020)) (node (node (lf 5570224147) (lf 139271) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 1695823) (lf 1941613)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 47834259308566) (lf 132507192107241)) (node (node (lf 10625473221738958618640) (lf 138554572243056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341791) (lf 16980353243) (lf 17249050873))) (node (node (node (lf 630801) (lf 3342685) (lf 630801) (lf 630801)) (lf 1342097980676988962) (lf 43985364615176) (lf 61029808136231)) (node (node (lf 99516071190675) (lf 14630469639) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 16040714439) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 279256166205636650) (lf 14564384969) (lf 679987)) (node (lf 801734203301724323) (lf 4228259873) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 1679533) (lf 1089543) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 10268893331) (lf 11274616849) (lf 10268893331) (lf 10268893331)) (lf 1466531) (lf 5839151171) (lf 69826572574799)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 1794139) (lf 8389361724)) (node (lf 125906229436579) (lf 13624729795) (lf 140202699612367) (lf 3227927))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (lf 6641602578041397330052) (lf 55530236715075) (lf 17248805085)) (node (node (lf 385055) (lf 1187973) (lf 385055) (lf 385055)) (lf 11879686315) (lf 14698520779) (lf 136904835915945)) (node (node (lf 14429642899) (lf 12483436602) (lf 14429642899) (lf 14429642899)) (lf 33538661834789) (lf 1794259) (lf 13503584177088541343790)) (node (node (lf 8117414157133615939732) (lf 131954818023496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107771) (lf 423388948615282714) (lf 140754468831452))) (node (node (node (lf 73733) (lf 3260715) (lf 73733) (lf 73733)) (lf 127005338443943) (lf 47833655337027) (lf 6913040483)) (node (node (lf 401425) (lf 15301910628) (lf 401425) (lf 401425)) (lf 4228243499) (lf 14027432139) (lf 9150666052579047833768)) (node (node (lf 119309428007063) (lf 16912621692) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 120960776290500) (lf 140203773452495)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 1810525) (lf 140754603065566))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 10403111059) (lf 10201653272) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6375989319) (lf 68727060930605)) (node (node (lf 87421711769747) (lf 102265856147496) (lf 87421711769747) (lf 87421711769747)) (lf 12416524441) (lf 118211661586583) (lf 132507057856721)) (node (lf 1335331) (lf 69823216705567) (lf 2072797) (lf 3187075))) (node (node (node (lf 630813) (lf 3195245) (lf 630813) (lf 630813)) (lf 12550774955) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 2214830101) (lf 136351522422836) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 136903762043033) (lf 141303956185305)) (node (lf 29140078370853) (lf 4026925088) (lf 14967070927) (lf 3326221)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 11953940561512599404548) (lf 17248805073)) (node (node (lf 1433745) (lf 11275378728) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 18143619768341) (lf 14362484822) (lf 18143619768341) (lf 18143619768341)) (lf 32988906012708) (lf 14430134467) (lf 16175194319)) (node (node (lf 4228128799) (lf 119861129461846) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 121510733439179) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 15503515811) (lf 56630687899719) (lf 6913024035)) (node (node (lf 1450129) (lf 16107217008) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 14027432133) (lf 15906463915)) (node (node (lf 119309428072601) (lf 98966247473176) (lf 119309428072601) (lf 119309428072601)) (lf 12416508055) (lf 120960373522580) (lf 62129856946225)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 851282596235411612) (lf 1567320846287716380) (lf 140203706269886))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 1646665) (lf 129757943210148)) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 14027448519) (lf 13429788193594314162220)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 972895731106496662) (lf 9445818464107210014928)) (node (lf 6644080675) (lf 17114325179) (lf 16980353229) (lf 3252619))) (node (node (node (lf 1417361) (lf 3309935) (lf 1417361) (lf 1417361)) (lf 12550758563) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 6641530511650192507012) (lf 16644104312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 16174948559) (lf 139104127590605)) (node (node (lf 6241361941) (lf 117660227125306) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 16711885001) (lf 140754200363192)) (node (lf 88253503491431971867082756) (lf 5570601027) (lf 17114587351) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (lf 56628003266595) (lf 125907840311491) (lf 17248755921)) (node (node (lf 1695879) (lf 12483338298) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 7315497035) (lf 136905372803273)) (node (node (lf 17593863946260) (lf 15302008932) (lf 17593863946260) (lf 17593863946260)) (lf 103915996995733) (lf 14832836819) (lf 132507192058031)) (node (node (lf 6375596059) (lf 136353804124246) (lf 6375596059) (lf 6375596059)) (lf 8389107765) (lf 122610245066907) (lf 8523726910))) (node (node (node (lf 1105927) (lf 3162431) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 118210990497987) (lf 55531981545509)) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 15906480325) (lf 130857723052202)) (node (node (lf 7969822190145161576584) (lf 119856968712216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954128038) (lf 52232641372183) (lf 62129789829168)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 16980353243) (lf 17249067257))) (node (node (node (lf 7379454313395251101828) (lf 3195229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 43985364631620) (lf 1892455)) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 14966972619) (lf 16175177933)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 14564384969) (lf 9445818464106941382832)) (node (lf 12013838499) (lf 17114325151) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 47830836371475) (lf 17046757502) (lf 47830836371475) (lf 47830836371475)) (lf 12148170915) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 12684861595) (lf 131953878499386) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 14564270233) (lf 68726792364093)) (node (lf 125905424130211) (lf 13356277955) (lf 122610245099727) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 15369576645) (lf 1153043565163249824)) (node (node (lf 927837191354318982) (lf 14362386518) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 6241755205) (lf 9150666052579048063176)) (node (node (lf 88520954929301) (lf 16107315312) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 14832787605) (lf 16040911055)) (node (node (lf 3468267126628559306774) (lf 126458467762266) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723570810909) (lf 999920078253867162) (lf 141304358887647))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (lf 26391030841380) (lf 127008023060679) (lf 55531914428452)) (node (node (lf 5570256915) (lf 1187847) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 5436465223) (lf 68727060930661)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 51682885550102) (lf 132507192107217)) (node (node (lf 10805829789) (lf 139654083887216) (lf 10805829789) (lf 10805829789)) (lf 8523341883) (lf 14832853149) (lf 17249050865))) (node (node (node (lf 237573) (lf 3318163) (lf 237573) (lf 237573)) (lf 96218878664867) (lf 114912455614661) (lf 60480052543558)) (node (node (lf 10268876947) (lf 14630838362) (lf 10268876947) (lf 10268876947)) (lf 132503030833321) (lf 16040845519) (lf 15906676909)) (node (node (lf 981886983952621714) (lf 119858847760436) (lf 981886983952621714) (lf 981886983952621714)) (lf 279256166205636634) (lf 16711885015) (lf 6577340466)) (node (lf 1351717) (lf 4094042145) (lf 69825364418639) (lf 3195149))) (node (node (node (lf 918828892453732484) (lf 1106053) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 1486237360290619458) (lf 136905372803303)) (node (node (lf 118207768879251) (lf 11275477032) (lf 118207768879251) (lf 118207768879251)) (lf 1466515) (lf 5839151123) (lf 69826572574767)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 52233044189259) (lf 68726725247036)) (node (lf 99517413531813) (lf 14161600707) (lf 140202699579599) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 55530505150531) (lf 14967054545)) (node (node (lf 647199) (lf 10200743941) (lf 647199) (lf 647199)) (lf 11611234469) (lf 13893198019) (lf 128108608430249)) (node (node (lf 14429708439) (lf 13422362641) (lf 14429708439) (lf 14429708439)) (lf 29140480991253) (lf 1728707) (lf 13503584176538181550126)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 414381199000682522) (lf 140754468831420))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (lf 15503532199) (lf 56629748359235) (lf 6778806339)) (node (node (lf 663569) (lf 15435874309) (lf 663569) (lf 663569)) (lf 7449468971) (lf 13758980293) (lf 9150666052578913616040)) (node (node (lf 88520954912905) (lf 17046683665) (lf 88520954912905) (lf 88520954912905)) (lf 12416606375) (lf 990910679371776148) (lf 140203773452463)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 68725718605901) (lf 140754603065534))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 12013723795) (lf 11274616839) (lf 12013723795) (lf 12013723795)) (lf 3288719401) (lf 7449731143) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 122609976533143) (lf 141303419347153)) (node (lf 2617548835) (lf 11732696719070832476190) (lf 1810589) (lf 3195139))) (node (node (node (lf 630829) (lf 3309933) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 10537345173) (lf 16107044871) (lf 10537345173) (lf 10537345173)) (lf 3557187619) (lf 12396576851988690042896) (lf 132507057823917)) (node (node (lf 4093911069) (lf 138550545711156) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 1777865) (lf 141303956185273)) (node (lf 55528357437477) (lf 1597507) (lf 17114587355) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 25841275035683) (lf 13490495683) (lf 17248805025)) (node (node (lf 1695889) (lf 12080021509) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 1679437) (lf 136904835899593)) (node (node (lf 13745439023113) (lf 14630469649) (lf 13745439023113) (lf 13745439023113)) (lf 32988906012692) (lf 14430134419) (lf 16175194287)) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 121510733439131) (lf 2089087))) (node (node (node (lf 1220741) (lf 3162419) (lf 1220741) (lf 1220741)) (lf 15503581351) (lf 56630687883331) (lf 13060754226330580041762)) (node (node (lf 1712273) (lf 16643981317) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 14832771277) (lf 16040681643)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819259559) (lf 120960776175764) (lf 62129856716849)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913260) (lf 1567320846287601692) (lf 141304359002353))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 7748434236364146507923) (lf 12482723847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 14966989007) (lf 13429788191944442740780)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 999917878962077846) (lf 9445818464107210014896)) (node (lf 3422871587) (lf 140200551866543) (lf 16980353181) (lf 3260675))) (node (node (node (lf 1679505) (lf 3342703) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 11289668610479358230546) (lf 14027432137) (lf 139104127590573)) (node (node (lf 6241624093) (lf 119859250413626) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 14564270233) (lf 140754200232120)) (node (lf 88255274378863047984037892) (lf 6644342851) (lf 14967038111) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (lf 10846892702916925472774) (lf 15369543875) (lf 17248755873)) (node (node (lf 1433759) (lf 13422362629) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 5436448837) (lf 136905372803241)) (node (node (lf 13745371906056) (lf 15435874321) (lf 13745371906056) (lf 13745371906056)) (lf 103916265447589) (lf 14564352197) (lf 140203907735759)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 8389107757) (lf 122610245001371) (lf 8523595838))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 3422724115) (lf 17046683653) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 15906611405) (lf 15839346858)) (node (node (lf 7969822190145161560200) (lf 125354526933016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128022) (lf 51682885648454) (lf 62129789599792)) (node (node (lf 2214846489) (lf 139653412798566) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 14832853149) (lf 17249067249))) (node (node (node (lf 237585) (lf 3244381) (lf 237585) (lf 237585)) (lf 8560118009301034123400) (lf 40136872591368) (lf 61029808365639)) (node (node (lf 10182728842672787832836) (lf 14362001415) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 97318524526761) (lf 16040714443) (lf 16175177901)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 16711885015) (lf 811091)) (node (lf 11476983971) (lf 1144019321196232862) (lf 52232909938719) (lf 3178761))) (node (node (node (lf 1417373) (lf 57349) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 1663051) (lf 136904835916005)) (node (node (lf 10256524826167014998022) (lf 10200743953) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170899) (lf 1728595) (lf 62129856897103)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 16711884953) (lf 8389492828)) (node (lf 99517413499043) (lf 13624713411) (lf 140202699612375) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (lf 11342766243) (lf 15369609413) (lf 1153043565163184288)) (node (node (lf 1187857) (lf 14630469637) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 84122774184073) (lf 16643981329) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571348) (lf 14161584277) (lf 16040911023)) (node (node (lf 10805829787) (lf 131956025983066) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 999920078253801626) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (lf 22542538801160) (lf 118211393151171) (lf 486444291670442020)) (node (node (lf 10134659219) (lf 1105937) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 6376005711) (lf 62129722662989)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 119311441748119) (lf 141303419363561)) (node (node (lf 10805829785) (lf 138555109113976) (lf 10805829785) (lf 10805829785)) (lf 8523341871) (lf 139103053766861) (lf 17249018097))) (node (node (node (lf 368645) (lf 3342687) (lf 368645) (lf 368645)) (lf 11745468587) (lf 128106595147973) (lf 60480052543526)) (node (node (lf 99516339626131) (lf 15301640199) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 279256166205571098) (lf 14564384921) (lf 1728691)) (node (lf 29139809902627) (lf 4161241136) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 253969) (lf 139269) (lf 253969) (lf 253969)) (lf 4094009381) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 10671562903) (lf 12080021521) (lf 10671562903) (lf 10671562903)) (lf 12550824099) (lf 6107586627) (lf 69826438291535)) (node (node (lf 12684861589) (lf 119860189937736) (lf 12684861589) (lf 12684861589)) (lf 4094124085) (lf 52233044189211) (lf 141304224653533)) (node (lf 125905692598437) (lf 14161633475) (lf 140202699579551) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2471068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e43fd87cd0fd61fa442f88a6939b12fc542485f8a06296c2a983b70a960cf42f589cc8fd30bc43f483b704770cf419b820d04751fc642f87d581121f543f84a0d87160d7231fc881005600a40118a0d0f0e1e240bb86bb096e01f431f86ef11452a0e2858a8295570fd42244aa986861dc2553c5d10f2d2a961d1878a95471b9403e4aa18dfe1e4a4e6c88110f2008c117822d139a027254fc02b005228e254ec41d0c951bae37486ea95371bd454cc6250cb92a5e2168a958c4a1982549c6250dea197a548c2270cd527ee17c89fa951f10f43344a8b844e293202ec05d15152a3615e809c9517009c012811a951319f43b54a8786861dba542c4c10f252a0e2f1854a8dd71bac03e4a818d2a1daa53fc4190a491ffe43987fe94fb1a6c5254a7b8f2e13243ca4a7985e60dd2400c875100129de35e8a1c94cb14dc2638792949f1bec3c9423b867e293a02ec05d01de299411d4a7387460dd252ac6fd0f29283644080231419290e2f88a708477290c02e888110f200a40138a55116e0f341e983d51126027453988b3070a0c4c3bc83df111e1aec162823b11561edc38b8a7589da1d4a11dc6bb0056009411d87310d7a222c22d88a3112e0804349864c94e717c43d88a718e421e92537c41f00f908ee014802505a608ea521c0ef027201745218a55116d298e1ca831294b30bc41a1833694ab295409c87970baa227c2828a5894a70e143bd4a4394c6220443c87a90f4e17c42f9809d057e0cf452182e314a6222a531c029004e1edc3d888ab1166298c44982f9066e0dd41be831307be223c169833f1115298e0148385143e0f7c44782d314c529b6209852494cf1bbc03e4a5594ce2952535c5d10f2529a638887a694cf01740778a65876e00a4013802507b60f64189823b111e298e44582f1067e0cda530c5570ee1297e2ab876e939b27342f7854a94bb140c2a64a5581de295252dc5030f2e154c2e8854a94af140c2a985ed0a9529563e4889a949f222c521c029004a08fa3f4c87f10ee1e5c3ca84c914a91f2628185530a9617442f68a4e85471bcc335405d832203bc151805d14850d662828a5686af1c2c3d242198916168a02ec2191116083402e8003000221dc1db82a9042e205c3e4880102820d641ab830b111e0cce178833f06650866445820d00ba000c000887714a61fa410c88170f922934400888f05ca05023f4ca530eb61d6451787e894b31e5c2e885d5113e295e2d8859c8fd30b8c02e887f000221dc526833d111e0b944498141079a200445b87c90f2a1fa452ac7010111294e51f8a4d111d29462ae8a2294870a8c445820d032203bc02e800110ee03e43fc87c9100205045268a42949f1e5c45b4a4d85e20cfc19c4a4b869a1dc2524c6f50f29291e211866e948b1af44514825904a050a51ec42b0cb928e6312863c941b1e241bc87870b9612dc5064a2190f2008c40dc2fd05f6008240cc87110311f461bf835a8ce31c2433542a38052009412187d1036a064409c80ef110221e402e887f0006000443b829d0546224c0a082f910021f243f488170112086c25d8a33113e19c41bd826b013a17a40d94671910221e41e583c901390a8e14e87d10546042c43c8881004608cc028819100c221fc0158029004a21dc33880890fce1f1442683db07ba0b4c1ad88ab09d21d6422d863d112e228c2798567147919c60c8867107b60f741ad87590eb628ba338c29d041a0174001800110ee229c10d88170f9220040a184f90ba614dc5108423098e225c3c988b705a622ac33f87110ce11f46151819100ba000443b80f90ff21fec3fe87c90f9a1f4440087eb103628e40a04a43911e29061728a3f8052009c1884a2b887a28aa51cc89b10fe00a401288771472084c04482431442225c1ed810b10f22204011823300a200ac01483dd05a60d6c45587590ab613cc31e88a3147b1a2c51dc41d08e928e60148025000621dc10d829d048528de33b876a946b1b643c34a318ada1daa517c4310a6e132432e4a29887a19ba151c1910546017c02e887f0006000443b8a29028628bc44d8a31146628b60448a2d0fd128ce27c85d3086214da518c2a300be000c43b821b145a205a517c2a300be000c00088770a6203e43fc8a2d8f92208412d4a2b8a0615542a6430b8052009c1854a21805600945104a298546017c0018825900a1f44412825a944f0bc41a18338944b19f4511c7bf0ed5288622b84bd08b5287e172838b06192876312863a94371ed450cc5770edd282e2548a0a942f140c50ac5570a95284e327864d096a1b9c03e4a0f89b6283a508c26d0d71283e160809c941b0a2c03e4a0b89561e121b4c75f06d21672504c7170f5e1e92503c30d140b07743284a0385f20dd2500c3d10bfe1eb24ffc5090ec127f60ab859c93f70f341ba49f986da1d824fbc6510c961a4410249f5841a0cf24f9c5130a2200822dfc5bf00f927c61d389dc93df0bfc180802093db1acc35c8295095601f24f5c3cd06e527a617c837293cf0af40ed49e58fd21f7603487c90fb9278e3e1800c93c3122c35b49df801a01a43e188730fb5277637086df00f9276e24485fb0b35276635e89d7872a1de24eac43d0a91274e00680890f8e21d43f449d18fd202224e7c3f70d612736286850f0041272e080854c9393089c33749c783e60c824e2c0e90a55) (ReplayFast.packedGroup 6 0x10408442e1815a0b82105c031041508c60218230884300cc210420980620822103c031040d0816018820497e71a443b847c38c4a18ac316800d03de1f0c439880e97e30a141704bef85f22e925f6c07b07692fae244859a97d3122438e86b097cf013c2394a478ba2186a329c20d148d106e20d865297cb1b5436b807c97c727743c34be184ca0dca5efc16d0ef51f9e3f38088975f10b45d74bdd8bda1ea25edc45908b60fa42064bd9873a1dea5ebc0d5073a0c3a5eac16d061d1f8e034885d0fc52f4e2ea8bd189f214da5e7c6bb0ca12f3620184548f8f1f1c006484190e221025e5c26b06e52f261be8372907f21d441f4bb983ba2ee25e3c1d304112f16027847497871c6c3d64bc18de61eb25dfc4ef0c352ef61368372977710d42a44bb9841a093a5d7cbaf0cb92ede270846c976b1a443b64bb38d7a1cd25d8c69b0ee12ebe3ab853a975b0dec1b9817513d92eae35d873897531aec3594aa38dce2a8a5d3c63b0c82189c2054ba5844e0cd25d1c22d06792e86562859b052a05d4505807c973f06b40d88a16973b10b429e4b9b8bbe1e5a066c2f90ec20dcc1bc83cb01992e6622384cd09b61d425cbc3cb141d17262e485cb00f92e5625e8536972701e403d83ac972306c41eb4b8f83ea1932546c04315192e3638c83cf0f4d2e2e01780330a552a062b08a8097130f543d44b878a06155c2944b8587aa17fc3d44b83835a15423f3c8730fcd2e06017817f0dd52dfe01780330a592df638d8b7b879a1eb228ac5b10a292de604480f70fda21ac3fe4b7785ca0c325bac3cd06792dce1698738967302bc0548423085a2ce25b8c2d30e6d2dbe17c833c96ab15b45aa4b6d85a60f8a591cb23121927ce2aa89f296d7142c5804b69815e02b435d87090ea50d5e3db835696cf032c0ac4b658ec2206e44288c110352d8e285876096c30e541874b5f8de61aca568c88511822b443b04b5d8b6a14525adc1e906212d6605780a91182023c2398475081e112a5abc48d0d612c8638487508a2b1714590851496a71bcc3ca4b33876e0cd22c7c6770cd5145659480af0a2a02ac2e28621124a169459989290b1e294c4824b338b8a16945a98b3296ab1a3c51d4b5386fa1dec4924b33921a24442ea8b3296230edc1de8b1096671e5c1db83bd120a0be4599837496a302bc0558620947702bc0548a3a969f1eec3b54b4d88a6090a5a5c68b15392d262818548968f154c4864b45840219ec3274b43877a1e52587c42d15312c0e58786688fd71fac04445158b4a14542e28b0312491eae38587aa968310b429d4b3f8cea192a59ec71b0f492cbe34688fc93df0fc423d458f8b1e1e7c2d2808f00de24944f78777158e1aec48086b105e62cba4f9c50313a927be2c7879f118222144f7858d142227ca4f7cb29118222143b089ef06de086259cc46d1211163e59c8b3d06ea2ccc2c78760967b169417989010f622b1c4924b398f060df459c4b3b84da0dea59cc925166f16943bd4b358d7a18e2599caf70ec12cc6068830e96571aec3264b298b8a249459485a5011e01bc52989050eee2b1c3bd86bb12020df417987c916561ac4597c48d165b141c3b04b2b85e61e8c3b08af714f12ca6591808f011616c43004b278d7a1dda592c0e9026d2c8e2e28b21924a16942818b03958e2c0a58fc797077a241458ec2f90ec12c6e17d876096330edc39a86f30f4d2c5e0808a5c962b100c2954b1383d22872588ca0312092c3e3798792961b1aec31c4b0b815e02a421e86830ac211ca584c6f50f252c1e0f4830c960b1bcc3584b0392022c06178876095ff0edc3cb4afd83d20c4a57dc2d304812be638d87a695ef022c03580cd819a056a57ac08b118203240844af3868204da578c3cd07592bbe169873495db179c30f4aeb868e0ce2574c37d0f152b9e116867295cb08b43374ae38f5e1e1a570c7af0f092b7e178832095bb0d0c178831c95b710b43304ad9846a0f7a56bc4090c712b5627d87c495a71ef43c24ad185ea0bdc0104acf8372035408a47c790ea1f1a4f2c9e501112b3606a830e95970b941bf830c93c7077435d8a1c8fb71f6c03447c58f8a278a564c42d0a6d2b1e1ca877a8763022438187ef10ba21b21d7c3b100ee0eba562c5050b392b0e3c487870b9e1baa12bc22704ad2b0638a822b0cd52afe505848c956711145594abd8a1a110c33485510e2a1c4c083809c8b83012408d45bf8b8216fa55dc43b0cd129762ac8a5c95731c243344ab78cfe19aa55ac21f06712ace389866895630fd42924aaf85e61d82556c22d0671183e3078134950b108c3394a5b883a14ba50cc20d0cd521de1a4876e8fd3083419c423b8692286202ec8a3153e229a000c05d01de000411d88b68c7f1b4c3c2423b8052009c012811b036a1fa411d888f06220c4c52082e30eb20df41ca889311661ec431f47e9910221e41ea83cd07a6224c04e85f10fd21e94268861f0b4a171452988b290bf10b432e47e9876e1ec43cf88b3070a1de41af86bb04b21aca000c0010052009c012811b10be0c4418982e307b21fa242fc00101de223c178885f04770bc411d485f876e1fa63cb85d5113e1f262828760800303bc44d80010052009c012831302360f643e447cd84021a34368864c8003226c077800114ae22da000c88f05e2226c0778027004a000443b811b0316)) (q (ReplayFast.packedGroup 6 0x32be2bf835c918b15e44624ca58fc6209c1c582e519490a9e53d879503be06541538a2c994b287c6528cae99eb10742954cf389f614da678c8670d9533be33b877091ab15e446a4ced8ac22752675c3bd19d30dfc61f4cdd99ba166a673c41d0d163396368864a99c7144c17e876099c311ec2c44cdf8092115a66ec1ab0b4133260248cc899b708bc339447788ee1ac266cc2290669335e33489a699ab05cc06080ec99a30b946684caf995e0d82669c6d90f1533461c48bd4999f12843ee4ccd86fe0d72665c1df06212b361728389159909de1c6877904ee0d6a664c9cd098e1162663c6c911613316070818499870d6c1af82ed0285330648080150032005c4394cbf8a0614aa65ec197031a0462652c193194932ee152825a997316ac3e98858996f005c4304cb5802e221261acc3501ad32ce0e4827504b529762ac8a5c996314f429b80bb01ed2976080833714ba0cec17d82fd0a4a0fd40214caf83be096a656c027004a000408b4cab883a1492654cb77070e077c4ef4ca7882e1492652c2e5070e0c3c3e980b5100a050a651cb310a512d7e12c8b5e94cb17745324ca1898e14da64fc5dd1541327612d83609937258c37a896099331e243c386ef0b7d325e33f8a8e992b18a431387c6992717446024c9183ae09ba647c6d90c99323617d82fd10f1322e116844518f1322605080a50485321e15082ab047932161f7875c990704e41ae4c8188061942618c561186131fe347876a98fb1b643c24c7b84c61aca63cc019002a010a63bc049048131d63688c6e98e71b743284c718092116a637c6750c9931b636c89ae98d707a43204c6993761bd44da4ba18f122e843c24c678522081243bc56510ed319636c8650870f0b941c34c6383a61942280c5010f9531862e789dc98bf1b34034886898bb155c3b54c5b922e238c4f24c598a06315e2ac8c558202152a629c4ff0eb93146109821113a5313e1bf830e989b193c32582930409312e0808336870f0e1c624c1e50619311e1218241038e086a621c6d9188617243c24c458a0213fc09e89d298871bbc3c382910512194435986b7082e135c55f4c41880607743274c3f85a60f7a61ec4db088d30ee073852e98730f141e189e4986f04fc4ef4c358fea1f7a619c56d18631a0c3b54c2f869215e43b749119222006400a801710a930b6312871b133930ae172875c984b30940a04c298eba18944c84c278e362642612c80113a1308e1bf88d09843097c35a4c1f8bfa17fc00c4c1d899e13642394c1b84da2eb260cc1ab02b5305e0248242982b2a8c03e8c13883e1942608c2bb057e076a115c22b0ce5303e1368be50d6530365f286b098171ae4460826e981319fc3344c07808a01042a64c05877a1e5a601c1ab02b13006018802f06412ffe39f87430d612ff60d7810897f710642364bf9881e11b25fbc2f50ec10156054805497eb007c0ec848d0d712fc629581810a4927fe17b89fe978f041419b4b57958e1ddc35e895e960f0104021833a91eb0114021867291e31ac446086f091db1acc474c651117f074c45f48e583d2287a470c321063e0a4410348dd8a0a122c242858b0842149246cc56d11ab1a0c3b848d185ca2c1a466c56d118b1a3c3b848c18d620a2c35c48bf850e081245ac9cf083e2d5a458c1e714390086456802091432274462488d916a2302442c8b1117d21e645c887890eb226443a4873912221ca438c88910e121ae454886a90cb22944324861911a218242ec89510b921564508854813b221404e4847910a211a41dc883107500fe016803e806b21ec01a4839804620e2464c031178d21f61578bf080ab00b402a4051805a0142029c02d00a50136050804c80970284025404d806e0132025c0370095027643e809c8033006404e4017802e027200ac015013900864748020918b236401048c191e2008245fc8ed004121e647a802090eb23540104873919a0082438c8c5004121ae472802090cb238401048619192008242ec8d10041215646e8020908f2304010483b917e0082049c093004102460488020808b011401040438086008201fc03f004100d601a8020907321e40104095812a0082020c041004101a641d8068906b20ec41c480d90762032044c85d0111003642e800c8fc321ac3f047d390d61f4a3e7c86b0f9d18be438862e8f9721c43e5481390e2204a3fdc8710ff51fd643887f48fb321c43ec483390ea2192418c87510a920be43a8846904321d4410481190ea20423f9c8750fe51fb643987ec903f21cc41a47ef90e6207a317c8610c5d0bbe41882ee8fdb20bc17747e590660bba044c7ef01111f863f6808880d31f9403447df8fbe01a23e9c7e100d100363e9800c8f9f1f3c00647cb8f96003255ec01915792e660228b988f8700a43e14b97808a2e5a5d1c2fb174529ce1798a7285ab029416a41bb814606ea06bc02701ad036601380d883e300a40f841ed805207b20f7c02903dd03e601c80f881ef00e407b42178076085a10dc03b043510ce01e8432881700ac205440d80561032273c0a709cd0136012804c8097009402544e9814e13a25e3c287178d2fc60568bf095570114555444b808a112a223c045088d1126022844880ab00fc02a44f5815e13d2076c02f01d90b7e05682de838702ac0e14051807e0142029c03f00a5283e0228a0e8213) (ReplayFast.packedGroup 6 0x440078013180221cc5e788a5158e275c6bb85a50d8e357c2b388991c5a2dfc42a4e2d910621ec01184f91c5616a46fa83bf078227926d6c0130022003c600889d1c5236ec6ef885509f2380419b80ef17fa14e46988dac9c03003c00980111bbe21541db8e2b11720f5469883d31c0138ae2ea87969c5315ac008800f002630044398d5f0b4a3764713cac71119374e1ca8e10980336ec6004d698d0a35a22fdc5fb1ba538962cd8e2389ba1ac22fdc7210bf61eb2710c18d031e1e5a70fc71b0ce538763d6873f0f51386e080855f150538660e186209c2f0af41184e1589ee36ec339833d08461514077853b1139384e35d87788b2b01c40078595183128260398071079a0f4c1ea83b314120272694c23106792b6618180130022003c4308763041a34a41db8ad89a5336ec19a833d02020d4a56cc3cd112a0dfc56c8aca979f004c00780111b7600bc0188bcf06fa0c8c43983951a51383640b8216979f00cc0188bcf1c19383e1548e0e9c23073c0e3830c9c1f0a741ef4e0d8026003c00887791a5334a44464e0b8cea193a704c457097a13a2703c8911b7600bc0188d9a9c0b16d431f4e039b7600bc01883a3064538062f8809c9b7b17c46de4c49872231226ffc391061a09e613c83de997f156465f4dfd898a19726fdc26b079e0dea6fcc39507bd37de3db87a49beb177421485369be718944354df18d0a1dc26f7c033005e154c28185269bdb1e5c53d85e09bd716c42964de984d60dea698c07300e2171469887b10f121e941d68da30f52187c1e783d109a202726f3c6c718d6379624e87769bc702d40a04de1873634626efc033005e37762dd8ddb8a0a14b231ac6350eb937662b58d309baf155c5c5c503171537562b48d309ba709ac04e4b7f8a0a2dfa6e8c3e302ce0f7a6e7c7b10f4936963128da49b9b0d9c1374dcb8bba293a6e4c5e70f51371e1c287789b8b07ac1c8830c9b8709ac3594dc185721ae264bc709192d36ee0098011001e0bc443980130022003c019802f0ebe14b42d28ac71b7622326dfc1e90c7528262f88a089b7b17cc04e4dbb8ebe00cc01785c50a590ac633582b105bd36e631386290f8936de1a8876e9b6b0b4c11e4db385a636c637a87348ecb187c3b2861a9b5f15a45c54dad8baa22e26d5c3b715f136a633080f318a1369e39187a69b4b1c6c4544da38386182c0d187a89a5b154c6964da18dba1b6c03e4d9f869e3676074831e9b370df41914d9987fa13342254d97885e10c44e94d9587520eac03e4d93874a0e9c2e4807d096a1e126c5c2911b1536460a785a09b1f13cc2394d8d87ea112a6c5c175076936261ba828906f5361e0ad8c191b0b067c30d4d8384021932684c4e71a12213a6c0c39903720f92692c7790eee0e641cb84991a4935fe31d8d7d8eb20c3246ec5050fe216c466a859d11ba16826a3c5c50f0a1e2414a8d4700fa12c46bdc6190c4606940e14d4782f605fc6a34d7984021b7436d831d064205fc03e4d7787361b243bc4d758c520b9c3ae444f8c4a1bd4227865c9ae30d0c19a444f8dea1e4c262844f007a1e546b8819b0c4a1af469c87330fce213431c84c5092e139a6b9c5530a49113e37a86250d7a1ccc22786389ae30aa45494d6f87160c3a6b6c19b13a135ae27d84250a7535a6113834704a9359e06982e9061d29be294852b030629ba6b2c41919fd358e00b8019008135862ec8aa0823f1074655852f0ebe04ac08f83369abf00bc019852e9abb153426c8aaa967f107c59f4d5b814e028422d89069ab317544c74d57817e03b2516c7bd0f11222e2e285b113450c2e516830b129e0ef44454caf99660d6a445c88b11f632bc3cb4d55839a07ba657c38b05ca2b1c3bc8d1b195e0d7436181631971354e37a8d389aa31394251430b945a0c2c6024caf87160b946578ac6994b03443f8430b8616354264ec6bd0e650c2e1c582e5158e1de468d830d1a6a1aec36181df06162d7e1ad8b5f0f290c2e66882e507160c2c3c88d390fb632943f7857f193935461c588ab123623441c38ac70ef233446a7c4a119e31f8c6784d4d8b4a2b1a6a5c5a70b5230e26a4c2cb07bd351e3dd85c50a5e188c30e84cf095a1dac23284f49a8b2e1c29585c31a87117c6a0c3f508411fc628285b10a5117863f885e09a7f0fec69ec4d3088d28b617282a712a623ec463894f077a0dfc3cb8d350f2a29ec3798a2d12961b64359825906b528b61bf82e515960d6c1ae81e303d628b269dc0370076237c0f4823e9a73029c05287369a6f02ac0578b230c3d34d61e18a5494cf1bb45334d33991207a44894b5182f2188a594cb2916a134c601780330b8a14ba594c0ab015e2ca43114d2f8b8a34b628185289a5712344784d29806200cc6324d27807a00e429d4d2589ce01a44284ceb89c2188a153cc0519d60a9a516c19514590a9e17288e712360ef41bf838716ee0d74153835a9a47308c4cd4d218ace16c42828caa93ab156c4ea4d1f8cba1d5c29b4d1d8cfa1dc266cc2fb19b1346e1c68d198d8a1de268bc2a10556090268ac2810ef1344e43787029a2316945744d0f8c5a084432f4d0d8a4a342e1fb84a70841342641f87dd03ce2e9a683c59d1a0b33542964d038cf22a72679c42519e53406068852c99ff140c2aa852499fb18944db4cfb8ab214a267cc29f048133de28285bb0a51))) (q (q (ReplayFast.packedGroup 6 0x2172011c1e305ce0c42009c6951461004634b8a22801f003c0098011179e22945bf802311120d04439834510c207a41a48acb10ba00b4454802f065636f438e86730cd610ec26980730d4d00be007801300222f3c4528b7f004622241a08873068a21840f48acb10ba00b4454802f006201c435d8be90b2a01d404e45958e3e370a03ac0231112004c007801116fe2f3c452834510c20d0443981e91596217407f8155037e06ca038c0130022003c4eb8ddf111900c6007801300222f3c4528b7f004622241a08873068a21840f48acb10ba00b44548dbb00e201d4018837502b6026407f848d067a083411e82d3115a1c24039c6b10d761b4c4eb888c80632dfc0118889068201cc0388dd9076900be007801300222f3c4528b7f004622241a08873068a21840f48acb10ba00bc45c8dbb00e201d42e8803118320dd43c9837d0de60c343ac8dbf0d761ac426a848c8063004c008800f16fe008c4448bcf114a0d04439834510c207a4565885d00e601c40188ddf076900c66dd83750b2a1d82017c00f002600445e788a516fe008c444834110e60d1443081e91596217401688a91b7601cc03883cd005e22b43888a690f5a1ebc1da89eb13f630640d583cd0bf500be007801300222f3c4528b7f004622241a08873068a21840f48349110a2b2c42e83cd005a22a46dd82d3047a083456c871b0ce60cf444e87ad084603bc2e8853c804700b44548b7f002600440078d3111220cfc43080231c0622547038031117200bc3d8802105a636ac1ef403196fe34c44488031036e008c70188951c0e004c008800f067e2184016888310f60ef453d879507be0a843ea82d31a250ac62ea8c0480632dfc69888910046380c44a8e0700260044007833f10c20f841f283bd05a622e4456802f804634c44488dbb005e00c4191802d11521c4450487af0f4d008e69888911b7600bc0188d9b001e0044009888d1abe2dfc6988891179e229419f88611106008c55b8def1b021de435e86c70c6e0ac43ee8899109e01247048c70856300b44548b7f1a62224419f8bcf114a01cc35d86bd115a1c2433f82b11bad37be0098011001e22345bf8d3111220cfc430802d11520b1416988ad0e121de435d8def1bae21d26f7c02d1152004c008800f111a2dfc6988891179e229419f886105a622b43848ab704721aec363863708ae108c339832b0d62004c008800f1abe36ec03a87610a06141444e8855091a13543bd87ad1c5a22e255bc02d1152004c008800f111a2dfc6988891179e229419f88611b7601cc038802f00621de435d86bd115a1c2455b82c51bae2264024823f041a0c8c1d987610d660d8c70a4dd7805a22a433f84f30ea12ade0098011001e305c11e8875041a2ada6afc0130022003c5e788a51abe22346eac6c9072e1de26afc0130022003c5bf8d3111220cfc43082cd005a22a470188951c0e0f7c1db83bd11721c6c3d887a69a63003c00980110216357c44683031b761d84281889d1a623754700833c9bab003c00880130216357c4468303005a22a45bf82271baa0d4a698c00f002600446dd810b1abe22343b08503113a0c0c5fe80ef001e004c0088ddf10aa34c460088b89ba7069c0844daf834e056a6afc303005a22a45bf89d7179e229435d86bd115a1c246af8da58d022a426afc70900e6004c1a98dd70cfa2ae4335822f05be1d442798b9894331bcc50c4b8b8f621ea2019c39103d60c4a016cbcf114a004c008800f16fe00b419f8873068a21c41198625110621ec01180331bde357c44e8567113210b454a865d05562e2c42a8ddf111a0e546b38e11042e205c40e87c709f635ac5178ac9033202225c5c011001e004c439888310f613e45198ac90ba217542eb88b90fd634c440c888d1ba6085a019c0130022003c6d2402d96fe004c008800f005a0d0c43985691baa3912016c0130022003c019802d10e100ce0098011001e2dfc1a08e4710e500b60098011001e2e2c44e865516fe36ec017803102160d4c191837d1b5e06dc0dc802d006613dc5e788a50026004400788610c4a2e2c44e8a2f1b76220c43d8023152a14ec106821301de03c44e8833d18a20edc1ef82cd046a1f742038a389b5f00cc6dd802f00622dfc085835306460df45e788a509ee2e2c44e83e1076e36bc54a853b1c930834077833c9b5f004c008800f1716227432a802d884610b443a8567005900ce5bf80130022003c6d7803310e60d4c723cdd90ad639164468d4d1abd00ce0098011001e36ec019802f00620c8c296837d0b4a17143bd888c9c830b340f3823c805b2f3c019802d1c81390e35e8aee9c0f0dfc7034e4188da11c4279869e9717154c5c54e3f873238f62d4877a9c77366c3bc4e398f761e1271bc5db0f2d38d6083833c9c6703c46cb4e31873a03541894e2f889e0082600c4f9180138a620286270c79389e16283de9b7b0f2c1e4809c9b5b03bc3f44c018baa14e23ebc9cd09d1012e3eb804a96ff00440078013180221cc5bf8def1b4b16942e28e2696ff004c00780111c5221c45e788a5180221cc4418023113a36b4446839516fe0edc1f081b91b4a22e456389d71c5635dc3638cb89b4b2f3c45283d507a602746de87210f4a27643db88ac96ff004c008800f179e229444e8dbb16fe22e419b833517fa08343d686f31b4a1c6c32f886a96ff) (ReplayFast.packedGroup 6 0x291a51dc031123219e451d40319c0e00c45978b3912112cbe45e80af015a027c440842d159214f468f875709fa13ec37986f50dfe1e5c330891d032e1b446288b2f0ea12ce632a853116b21a2c20e891d16721bd468f4e078116023404785d51222380605585d1015e16c430d4031922a00c45944af395e623e47008e070a2a14a2703c8bd013e02340458881011e13dc28485050a0e244442385d51c5630040e2853707820efc7194e018a620234045808f1232145429485090a0a141c57a8911108e38ac1db8ba295e702ac0548af29be703a42944b118c7a1d6418840318a2a1d8c6f98925193e1e3c3e08b111202189429888bd015e02ac04f808b1102023c30d85d10c021e5c3c983b707820efc37987e10fce1ff40188909085a2e743308cb11b3203bc106833311f900c632a8531015e02a404780311b1b11cc6c684748063189432a8531117a02bc054809f1102023c34c874311fa331c7008e0708da100c31e86390d8e141429487db01a203a447c80311b01381e2258e0387f61ac2700c62503c2084431e8a9508062ce26f9c625015e02a43de891d15262a6c211842d1672242420184730c7a071c6f94b118c4a14c405780a9162224943de891d1536108c2168b391212100c239863d03c637ca588c3030f1e02bc055808b00da01ac047877313ae2b1c1da86bb0b4a186c2e886010f261e5c3798b110b2e1ac26f9c6550c6222f405780ab013e2d743de861b123a1a7c2e886f515262a6c119879b013a10c41df8def8112377e40e8216882b1b6c20a86b109b61002630c67b18c11db634b83470ed9376619c8e17066d375e13686b69b570c8418e817f1b553736179831d1b7b0e7c1d0807c9b770bd4190831d0c9a193c0bf84b51b570a5403e4da98faa21ba4f3c6a90526279c4ee4a55853e29526d0c6851495366e3bb877b0d860e3c3ed4d999a3e14dc29e86ff0eae13ec27e8da89b2b0d341a780509b2718cc3654d798a06155c2924501896e060c03e44ff89fe14026b6c17102b5358e175875c8dd7358c2e585c90dd60e943c34c258b12160c0c981631849358e3c48785074e1baa6afc89107561e226a3c4f30ace1862698c553169132663408225844a19aa56bc6c715ad322e2d88d2c98f31e5453d8e2105422742630c6810de1310e01580290c81306e3198d7c982b038c075815a97fb03245fe487191f2005c00c801510e1303e3af8335067206b4084447188ea36642384af180da01ac5784c0d8a321d82237c7b108dd301e16889e497cb2cb4423400f801e364a5f1c00f1b292f3e0078d6294cf003c5334bad801e36825d0c00f17c52e060078d7894df003c5374b7f801e351a589c00f17412c1e0078c9894bb003c52e4aed801e322a56cc00f18f12b0e0078c149547003c6214a69801e303a509c00f1835024e00780929413003c6064091801e0242020c00f008127de0078b06812b003c04a4043801e010a4f8c00f180d0116007804491eb003c47a49ed801e2a8a2e4c00f0b9127760078bac9173003c5f248a5801e2b0a375c00f0dd516fe00785be913b003c5094899801e27da03ec00f00f9225600789ec9123003c4ee4749801e27c2237c0af01562bb218ac18302ee0dda170c00f0ebe011401f884711221aec44a88b910ca29a418a82e10e92008444e852d08de2e043a387888e93003c45c8865008a0c5453482e111221aec01f8899113a282423742e1801e225445287890ebe224445c8ab70a5a010c02283150cde21ac43286bb012600fc50e81dd15b201dc075887316262184129874905c12b660078891108e2772452c00f0ebe225444888b9156e14b44238ad8862b003c534889511221d7c42388a50f120c54233852d15b305fc4ee4315912a22943c48a69117222443af856b156e14b40bf8314956f12d421048a594d222e443288910e86008430488a494d3003c448884713ba003c448875f112a149425a88b90842100c29488650d76011401f80eb02fe21cc3c48a0908e618e4635862510c21a1c4354a099172219444887470042183445248b98db22242452c00f0c621d7c44a8891108e22944ee86df084214b400780410ebe01142a888a1112a05fc0b987890b3a1ec442a887903ce22b62ea8792914b003c3af8045112a224435d80430bf621cc2b38525080618e4635862510c221ac343866e913b003c02180450806119c31c866f1be5226600786310e562254448875f0086024c01f88470f120df414a85fb13ba27c44398209113a05fc42e88990a5a2344233825310c10c5618a80ec912b003c448884718c122462e2800f01261e2c45288910ebe025444a852d0d6e22a6253848c914b0a246e6489d851e0b8244cc75f112a14a2448c00f0f0a1e2c04888910c121fc444ac37d05c6034418a830f10e522463af859d06d205d40ac48898de619ca442c5c515a5220e143826e83cf003c0f3487b82ee056a3d7c4bf1ad917ee2fd800f108e1b842e4800f108e1ebc4ee45fb801e1b4c0108043008a21e443d86f30bf521ee00786bb0da60084021804115de293443047af875618de3d887888bf71bd4339886a83cf1bcc37a88f510d502762ef83c10f3501d63d8878480e71c24336407181e614e40c78114806308d411c86610cbe046c08b82a1031638ca017c1e703c2277a016c00f0086010417182e516ea)) (q (ReplayFast.packedGroup 6 0x192c328824b0d492d1e35d86b096731af43bc4b2f885a198a578c3971a312b462648ca093fb144c4fe4a73917a027c1df83c113a1293e0fd832290930efc380879488df122c53943658d7601ac3bc892482730b4c60b40f5872e0f7a038c4bf09921cca035c0af01562d7403887bb0f7a1ec4490806b0ba2186c5a380ab16ba02bc03887bb12421ec43de806b0ba2186c494808d0116023c03785d5122204e42b58ac50ace14142cd848b084214b45688cd481ab122c2cd407196522f7c5a380af01562d7430f80f50f1224a42e88071165e2402038c915015e02ac5ae861f01ea023c04585310c021e241be857b12520d9435d85d1165215ac2b3850511f224246bf8d6719e61aec3b988bd013e22040f181eb0da61f1c3e5891d1092293c23e80d5061e1d6c3c980710dfa274206ac857013e220406880d50a5a1f7c2d684031aa103d65ae878901ea022c046808f16ba11bc48884f9015e02ac30f8b2916722f7c2e88537084601b457c871b0ce62bc4116832b065e089c1038c0d06412f7e36c836496db19ec4e44b1996320f7a5acc2d307c92ce648c80f5011602340478b5d08de244427c80af0156187c2e88b290ace2b244844b2f87463014482436596ba1e121afc62903d904e60558b5d015e01ac2e8861b125215ac56285530a0a04e42cd86d919a6122c1be83650de61e44359825906d60d7c482436592520234045808f168624141b2815706d6042442386b315e72e8c394406b9252023c037806b122a2bcc1de890505f21b643c986f3160a1acc136876107fe12342898846948f02bc0558a470c352bce3cb8928948f178c018890c80d724740358af30f2e15ac1de8905076e24342b38909148e246457ac42d1535291e17c8761148e2bd45d14af38aa601aa539c26d108d01ae3188b5d015e02ac046808b00da023c30d8031121a178c3cb8793076e0ef437a890512320be45798ba3067a083411388fd040e0b4c11e806b03d23302035c0af00d60e8c53983230182361a579c3bd120a0be42a1876095631cb41ef481b84fa0f7a299c6bb0e5a1e2c1be83de848b0cf4122833688671b4c56942c9836e0f82107c15706f1062e1ce8bdf062504d60ab85a081eb24342f68d36806310cc4848031059233ca018cab1103603bc01889190a6619ec47e8675123a10cc48488bd015602a404f808d0116220404780f501a202cc09788f901e601241648a4f0316206409a87cb1982083c06a87e7188e0b3c28a852f0fb6100c2728c70948f0be459687610a12211a0c5c433121200c448c8ab10a6619d448e881b01de19ec47e80f50592293c05480ab01a204bc47c804901e602cc45e809f0fd6083c0c542c9956200c448c85330cea1e3c046808b011e1d8c2ea8a4712222ca42da87c081eb2bcc558881b00622464299867b11fa19d448e86310866242445e808d0116220404780f5026a33043fc87cb0c5e13f405c875c826b206407788bd110204d447c80f100921f2c10782d3188d03d621989090062246455885330cea2474527881b01de19ec47e88bd013e03d40c587f9120204d447c80f300921fac107c2c9041e090209ac0ab01520d0409a47f985ce332a07ac8bd013e03d43f586fd077e1e6a0c5c8bd11021f1c3fc8433121200c448c8ab10a6619d448e8a4f0cf623f440d88bd013e062c07980490fd61bf4164879b055209020c5c0f7032e062c5b64af38a2a291a299c81b165e14cc27d84fd0eb61d5c27b803112322ac448a8515148e10cc48487970f260ab40cb808d0116023c5798cc11672130437d8455123a100c340852711fa03445ad4b39917a027c44089d10f8e078c31e8403004603442934b2f8062246448a8515148e10cc484881b0f2e1e4c15686f3032e22f404f808d011622040478df50a6e1fac211842515e619cc66082271aea23f43e581e901660ba41884af38062246428a8a470866242440d8797076e03bc178833d066e0834113834111fa23e45798049048203441ed811a8f9f1f3c1774ab1886600c448c8531011e145452387930de619a42238507156100be017823e9607141c6534845888e19a240dc515103600c448c8a470a7a108c581481b903614542928a4709ee14e240dc81b0a2a291c29c481b811a022c04784f91222380401889191036105c045808d011e13e448886430cea19ec21989090f261bcc35987f111fa034442288f91477012408b4845811a022c04780e901ba3304185884704da241240dc43300de245428a8a470f261bcc29c84f70eae14942018421161a273a219c031123222f405780a91102113451d89150a2a291c59786870cfe23f448e881b0a7a14e43c984230eae13f427d86fb08da10cc20188450c7a07843e3481b806228ec59780ef123214545238915167223e405480ab025e034409a868711fa02bc046808b011e206c1a0846d1982100c0f48b10967303bc48c8515148e245405780a901e603c440d8b3908d9206e332843710362bfc19e4b398cfe247434388fd0806103c22f8793117a027c44086f30dfa1bec33989d1045a3254423863d03d227fc4804b2f806228ec28a8a47122a246445e80af015a02a404f888108e611d421183f5080614dc29e875709fa13ec07787930f2e1bcc1db82ad032e206c19e822711fa18e431e86bb03c21d443e3891d0df62742523c0af0156) (ReplayFast.packedGroup 6 0x270a738c02f0b7a16e403e4e6f8ebe141c284832103e60102736c0e902f605f46ce875f0a51396e28182f914ae17b42a98105020e1eb42a484db179e396c15d837b02ea056a735c345189539a61498322996b00bc00c8cb49ccf1e9c5ff833c9ccb00bc1008d830c9e12d46d544af8c3a188425784f495031efc5404dbd805e36f2731c2911cc3060c1d94e5f852a0a4c19247f38fe6202272ec02f11221aca65bc02f003232da628c02f067219bc628866a9cb70f3c1b982bb0f593966294852d0ace108272bc02f0b86171c03e4e558b721682729c02f002a00642fd4e518d6e1ac415d826e9c9b00bc3c38e4d1abd393e0178017002a006442e45cb805e357c2e58e4d875217225d0c2b904dd172e0178d5f0b962e826afc02f1abe1e1225bc02f083a32ac325864f17e212dc149807c9c97134c1fd848c9c8f00bc242807d0b6e05242ce4a298d0e28a2722c105067938ce0fa8c109c5b00740844e178e4e1eb23a3c61d0e8e186a70ac3710d6d382608e8e0782f2070a700c2c105721aca6f1c6750cd536a633c866a9b4f053c1bc4d9782f2186a6c3c4390a9135c6272840908a906562c38583032a378a16cc2d90ea535be0d680ce9aa3113c4b14d2f850a0b7a695c55d0a913476117866a9a1325c40f48944999725d435e8970979f00bc00a8bce9933189431c4c9184460cd2631c17f076931861e98da694e317f45384c5b805e005c00c8015111931460d68a0e97ff0afc55c4bf9820e152a55cc02f15712f9635e870b13252f1e17e8bc696d300bc0b9807c96cb029c6844b63807a365a5aac2e51add11fe01d8c50882b11fc20a411f8ade047a59fc8a718b52ca63728b3e94bb140c52e4b238e2a32623d7c0a70f5d2c2e2a98d2e93d70be44f54b05856e3242018c4d30061220e0e9888295ef00bc00b8015003221aa55dcabb11e92b660628dd291eb00bc00a8019002e23d2546c02f15192ae600b8ad8918b0d244624a73876e1e52523c2f1063e0cd41be83b707bd281617f87609253140c3b0492581a60c42490c2f9079a0cd248ec2f102020d0419c4919803603b248ac37d187d243645f86b2921303a41a58320920b0e2c3bc49018ae209ee1a88770847b09fc13d823c91fb074c10348f984da1aca440c37d0ef1211e10f83348f3b0f841f2829f05a91d5631481c70c7514566d4870686cb1f9c057c7010f2a0aa404540ab8cfe2ae2054c01d01d902762b88d1c811f09f414183e4811b09ec16a408b8c4a197a037c2f11ae101b617c8b6280d71b043ed403187f61122017c0ab0a2a02bc01889090ace186c017806d12421ed4047808b00d624945aa891512521efc48e844f12322c2c300850501521a0c23a840f16c901b601889090ace145405580af0c360234047808b1252291c3008503195624542e8806d0846151c21e8919152a08346028797120a0edc5b7406d805e01b448e80311212159c28a80af011a023c4948a47015201bc5fc8473091a2ffa036c0311212159c28a80ab015e186c046808f011624a452386010a0632ac48a806b124a1744054806d00de1cac22786f1123210f45fc8793091a2c12046c0ab0a2a02bc01889090ace186c2e8808d0116023c47e85e7122213e404e84230a6d027e35d8a04813b00bc3db80ab0a2a02bc01889090ace186c2f3879d00d602a4047806f08da2fe420e8d2a806301ac492809d120a0e14018892906ca211c3bc40318eaa24840358925013a24141c2809f11020ef447c8031121923e604e89050a2a02bc05585531926186a45ac16907c1211e0358925013a24141c2802f0a2a02bc05587b7123a1af448a88470c3622d432881dd16ee24044ff82f103f62f9245ac517082e2d92423c02f011a01b4047879d0bce1acc45a8c6304dd1d5604e8905005e1ed449483bd015614540578569199500c6018856b07c21de447c81b914a638ac1ef84a104fa32e204ecb1d005e027449488470f3e1d52423c5050a12141c4238af70ebe2cea04ec0ab0a2a02bc04e89210ad2186c3c7808b011e11bc30088bd8a0a2c72237c503163902765918515015e02ac04e890d0aa629ac30d409d805e1e3c03587630f821cac4928b230a2a22f404f808d0116023c018856b0c1223e43c98795013a0be42ee85d5076e0efc53987e7122220c441485050b3627f4594846f0ef612842d580631b0205b40b485c105a92ca628a802f0c1227f4282859b00d624943ca83b70ef211be1be846f06e52c8e379875516392c7e27c85d5159123f6486855316451d56047806f0a0a1424283848d1422211a388c5a90b4e1f72056c7290d6500be05780ab0a2a187c01785e7125214142e88b1e805f2ca42a9890d0ace24242b588f9015e02ac28a861f0ba20234045808f122213e4017891d159224640568b290aa602bc05585150c3e023c0458601121a023448884f90ba214dc211856712122b2470f8918815b083411388fd00922bea017cb290aa62434045808d011e244427c806b124a02bc05585150c3e18042b389090ad623e42e888bd015a027c036888100de14e4564853719e603c448c84230e222da43a987550ce61ddc3bc8c610cea08340b785a711fa2454024802e9a6f1e5c68cc1970a71332e553861a99430d243b84c078596301a606c2271c3d2a16542853a964702bc055890d16462f7e2f6861a96bb)))) (q (q (q (ReplayFast.packedGroup 6 0x8f44b683850ef21aec35e8c27131e1ac43398d031a791d1e2818365132e08f44b683851c26140c284850711421d1c3918721002e17cc5c447478f4a1acc2f885f30a6709a400b451b8b8a01d21b2c5330a06221411e896d0a12141c450875f0a3626643a3895b05ca0dfc1b28c1904b2076a3a3c503047a25b428d8999077a14cc442899316861bd42e289910a06142428388a10ebe08b43a3832306420df419f8a4787be0b4c4a347478a06142407480eb181e224418c878a8a37140c2838509047a25b428d898f0a661d1c4ad8a4707521724569c7b11abd291e11e85030a66141c284896d0a36263c3a3895b0ebe35b4191851d1ce91d1e450875f09ee0b941bf874703b60964468894706b61d741db86251322309c73b8e1f0cd61a1c22345338a0608f44b681dd0a662b2c4ad45338a06142428388a103e6251c0fb85c903a2077428d898f110a264c11e896d0a0a263448588d7113614cc4cc863705a60c5c18d8a468a670b4c1de8c050bb6176469a879507be37443f3853307021f6c39c84970c81221636988848e8f0b944688947044230a228dc503047a25b428485071142146c0fd895b03ba07e42e486d90f160df45bb451b8e8e1b643c5851b0ca11d1e36c8503047a25b41b1895b0e8e060c569837d05ca142428388a10ebe1944326841d1752076c12c8c1900ea266260cc3bd06b52b4e3718ad28e8f140c284850711421d7c53387470ca21934144841d0a36076c3c287bd17531d8c43dc22d043e1a921b2c21f06150d8e1b183a907561d1a1b1c75f064635b428e8a670f1508f63b1850306ca263c11e887b1332374c1be8c19076e0d8c3ca86eb0de6265c5d4877898331d8c2818365131e08f443d8dd30a12141c450875f183205d459d4c198ec6140c1b2898f047a21ec6e9837d0a0a142428388a10ebe39ec1bd86eb02b630644cb81a7033e1dec2d28daf03a20cf26d7c9ed113a19446d785170e9618726e9c5030a12141c45085050ebe374c6fb83731cf7074c1308ac29bef09b41bc81a902b5374e28189990a12141c450875f00ee37dc1db87970ba2395c1368379035205c46e981d103ea07ec73d8e7d8792005a73dc5030a121d7c276861b0ad604241a983389ba71d7c0ed82bd1ba6005a6fbc5030a12141c450875f1779374e2768daf8c36187c28b86510e86193a43dc5030a12141c450875f10f60f345de4d6d8ebe03ac191487b879a0df42818365131e08f443d85090a0e2284282875f1ada0e9c0c1817502f6265c1bd877903a61aec328864d0a2e1edc3d387410c4535b645089ed1ba521ee28185090a0e2284282875f00f201ec56181d103a60f3419e8daf06f508f628185090a0e228411e887b132e35b435d877906fa09b44f54d6d8a0a1424281850711420d944c78993047a21ec4cb8d6d0ca2107c6e9c26d0d66375c390848c9adb2634485889b03ba07d40fd894712b637844eb82d3072a2b1c361824307be0f9418985a90fa60634089880b037521ee11e850306ca21ec4c74c138ca2107c28d8bc98f162e2e1d38af3874a01f243dc7b10b8a1e243c283a714cd1d1e03e8a67182508f628189990a0a26344c98365131e142428388a11216235c44d875f04da1d1c1db879514f61e5c37986f50dfa176c50886b313221f9c35d8bad0db21b6c0af89971c961de43bb86730b4e083411087db047a251a3a3c8a104da0dcc1bd8af313b90d9628185090a0e2284282875f0c6239ec5c5899906ca1d1c43d86f30f2a0edc1bd8af382ea056c04c8097034e2bca43dca110d661d2414a84ab0de11d1e28189930a0a2664284850711421d7c1bc837303520edc0ad879500f21bcc37a89911422392c57343658a062e2c4cc8505131a39ec284875f0dd6265c1b2837d10f60de41b981a9076e056c6b687950f2e01e437985d10a06142428388a10a0a28443598e4b091a1d1c276861f0e8619a46e9899086cb242c46b889b0ef21dec35d86c90d8e16a435987db0de61c243ca87931322066c2ec83649717140c73d875f1792265c2828509079a0dcc1bd83a718322e2a5e4ce7b0a06142428388a10a0a2f244c986bd0ef20df44f54be5880614ba5e4c75f1bee1c5c38c8be5002e1de41e88bc89bef1acc36a8a11091a13546fb4e7b8a061424283826d11411bae3de86ea9cf309b40ed4e778e4a1eb426c86729ba7140c2848507114209b428c875f09ee39dc2b5808b0f2a08341db837b1ba60cf273bc6250de61bd435989930d761b4c4cb863b03ba1d743bc837d060a0c8c4ad43b18f2a29ec1d8481b8506206a13cc27f04f139d6448878a93cf1c343878014805f00bc4f34501805e14026cac02f1b2936ae0178daa9b9b00bc6e646eb805e1baa6ddc02f1b75003e017800e97c700bc5f14a67805e299a5d6c02f17592e060178b8094df00bc5374b7f805e2dfa589c02f16252c1e0178b0695db00bc5764ac3805e2b0a551c02f154529a60178a68942700bc5094a09805e282200bc02f002d00560178014803300bc00c4c1f805e307a4f6c02f13d92e5e0178b968b9300bc2e449dd805e277245cc02f11712af60178abc914b00bc45245bf805e16fa44ec02f11390146017805080a700bc0294a0f805e283a03ec02f00f922560178894912300bc4484749805e1d2243dc37906e606a443d466d887619b2739c9a31c56) (ReplayFast.packedGroup 6 0x1c7c0d58f3a9e0f088c19a833d068a3c1a7acc1fd06393d5e3e0861f033e070a4f3c9e7086716ec21949e78a0a279a7aac97b138625a47a7c38b06c13d362a680bf13e13cde29986b293cf16c44f34c0384c61ada4f3cf4d1e6e1a6403c807b094e3d042d08f5119ba300c00d89e70d6a09bc29482db1e1505260a481531e9e01f2765c33d066a3b2c0204f5380fa09bc07080929ea3166c7a385a09e9f31ec0484f4d8ec20bc417d82fd10e62234430886511ca21727a5cd0b0d613d264cb89b5159226225fec75f067a0cd41a08bfc9e8f06ac7804f4588ce119430c4a838aa62a0a7a1c3bd12e13d0668584210966166a79fc3bd12f13cf60f489669e7700540ac4f3984ca1ada59ac9af137a2cd44e14f378d1a1a642104f358ec20c0417f89f09c2b0bcc70a4f339c02099435986b709121ca2798c1ad179d3cbe2df83a5160d3c5678a89989e5b1414580479f8a220074245879e9e570bd417b89f09e5306040c183229e4b0cfc56f4ef586822b7a777ce0107ad0dbe2d8836e9d43189459a4aa794a625c24fcc2c11d411e8e11386728f3f168c0bb81a902b10dbe1db8eef0f3e2a9c70084171dea1e8c1b78f1d012a2faa3d1c50506de1e8c4fc86b29c2b36f41914aa79e523bd43cf8f251c023c7477783b71c2a103c5534e158a0a342c70a85a09e53179c792c79f06df2b141b787c88f3f3bd4700879f07ad2fae00a8aa68f3f3bd47928eef083a107c2f385051c022b145f5815900ee05c45d086b307ae166c244879f0e163c9e27a861e9e23142c7884beb8a262fac00a4f259c023bd41eb8ef50bce3c8e282859b0b3a342c78084670a513c864bd896905ca0c3a77ec9ab138226fc77e89b2954f2a9c43c4f1f8f2e21e278ec01509aa04d628981349de725dc4e08ef312a13c5e78b89789e3725cc37a89749e3325e44e18f1792a60a9c4b34f1592da0c2c4ad4887995a221a666c2e51999290652088929a1334244ab4f138aa63c3a788c5f5003200544f84f0f8a962d245e78105087e011222fc45f1e113c361a3876e9e17181c30487529e130fd42234f07818a0422782c01500413c0e288851301293c060608eec9dff144428980929dfb113c4dc4efb80f201ec1d94ef9872a257a77bc1f7052d3bbe7778ef51c02005a77ac1b103522b12133c26703b53bce15389649de30f541e980169ddf141424486b11d3a166a776c17302b1388e26a8e2295b726644db8adb131528361728a0c9dd7119c22f854891370d3444d4ee9936210b44c24ee7874e01f2772c23d19553b8e24c8cb89dc31aec3bb4e2f9c5e219276fc2f30d661b5445c8da79b7a369a76ec1ad034e0dea06ac51101a93b6e0cc81189d3f005c74f4ed9895a12cc3114ed78ad6250276acb310a5931f62dd8c7c8e9b1d4c3a682af050a1a3416f4ed38ec20bd417b80449da308847534ecf8ab237ca41bc837078d32fe0748cbe9d9b19ec3354c37827630da765c0fb06a53b2617e82fb05c13b1e1ea85f30f593ab633c84b6845717fc2fe8ec7045e08ac17d8eb10ce508ae117833d1d5a151c1154ec785fa00541178e449d8b0cc43394ec385f60242760c0d11a592f76080855f0a9e2f743d283d5141d361e2aa8d869d7f20b43ce4ebd84460cf275dc3d307aa0062076c52b17e203b275cc22306753ad63048eb49d6f1a1c21b89c89d6b18142924dcf8be2373a759ce570a523a24076466d8e4a19b2758c44300893abe0838e7e9d5b38d419e8e451cfe3a940204e3587aa38d2755c39507c13aa61a28055025d3a9e33d866e9d4b110c3394ea38c4617ac27a4ea185661d4a74fc015003221e274ec4dd03620b0400b4e9b820a143c2a84e998e3e1c745e74c1f90261f7a333c5ff020e0f5404b8ba30cce307c2a8850f01213a5e178833f17493a562218445002a0112749c17b0385228600c8015002e2282748c22f15da1542747c5fd1d1b1c843d64c9185e20cfc6484e8b80fa107c2924e8980f205e427a861a9d0f012411f4e858cd608bc55d4b9985be2e62741c56b1cae14a2740c1fb064139fe3928727179d39ee1018dab0ca1307e60f850d0aa139de21c854e9c8f17a47234e1385ee0bd443c4df9971a1e9c38b8bce9bef089c19c4dd38a0a36be562859b029e121403e4ccf872a37e41f089d7158e09f463c8169199d366e35c88c11609352e288851310d534f61a4834700a130f62ab8b4897c30e945f046378b8a18da614c69b0ada309e1a38770914b0cfc1788daa8dd322943748e4c983317345f14ba983ea193a44dc1f306391ba63748be28e8f19ac61e866e86cb07ec328423d8a061d1c4cc8365132e08f44b68505131a242c46b889b070a0ef45298dc707c20f7c2d385a910361f7463c47119a6a1c445d48c0f8df617643c94ba9878a346c6a587e71b351c4669a8d1b0f2e29ec2ed87e713a21c446cd4b778b5227923a3c50306ca265c282898d047a25b428485071142071448588d711361d7c1c287470f6e264c5bb86550ef21dec68d86bd0d8616a44c787df0fc61f4c3ed88131032209c4058ba9076e0ee41dd87e709761bdc2258c0f04660b4c5b883e509c2138c0dd897d0216159c20e805108d9303e0e2894703de087c50f8335067e256a5d4c3df05960b4c396821704b6197c5c4c75906b52dde28185090a0e22844c8822d0e8e1edc4c98365132e)) (q (ReplayFast.packedGroup 6 0x53c7008b3a862b0ddc065831505e619440fd87610a22144c6a58e39004212142cc86f51b7a29cc53c431586ee0c547118cfd09160d9c1db8e010362005c5f543679c4633f424585970b26162c2428b3b06ce3dfa18ac377019619447cb84011f1e3e544468e39136a26ec13681f9090a1bd46d7807d0f2a0edc18a4f978a22144c71c84890b323e5c1368b3b0d6638043944f978a22144c71c84890ebe024c020886b00421ca437a86b30f2a22fc1db82449f2b032c1bb865108023e3c71c8f95090a122413681f90d6636bc03e87291c020c527c7c30102ae27a44fe85a31e663804242848900fa3e3c00a4f9581961004439809501261ca435982651a9a36ba200c48b08021ac426d8cfc9f27375c13681db09121acc15f87289f2339c429649e982ae27f46c48e7086ef032c34689e91f16370c74f8f911f16370c74f815507962cec32888bf06ee08127c8c2f30ca207ec7c94f8f835a3e3a65ac015196927a67c889e89f271d84288851301213e4617987c89f1f060406749e99b863e2c34680cb13d13e361db8b5293d327a43284f898f2a0edc19e49e9917e1acc35b86f30f2a0edc4f48f8902aa1d7c1bd4f89917e3e244f4c8bf002e081414889e89b871c3c6e14bcb9c022f2a7c5c4890e1a1ac27c4c15506ee391a7c3c5b10a493e1614883b486ef0a441bb45918a2200640aa85a284c30e544b240cb8b62032a056cf3904ca164424482611b1202b41bb4f83870a25ea130c2ff04c20dea78ec94b130231c449b4bbd89421de2065c0cb07ee0ca2579c78b08262bca161c22305850ca62888cdd06523d9c00c436b85fe2ef21b3c36b0b2e2cec19485d1015a0dec132826b00fa05fc1b38f831e390d9e4358021161221e2056c30106ce024c0564f7f8ba233f42cb8f7f06e90dae1b585a096770bfc59d4f83835e033a7c0c21f066a092c0ed436f874a1e2a065c36f163a032a7bfc301004221e40f387929e7b3cf44a9436f8a261d7c1b78f7f0086010419e4f7f81960dbc6eb875f0b322cea750c093012a0244750426784ce005a71ccdd7012a33f63588f670e510dae1b586b68197032c67e85bb1c713df62828f7b9ea214a27bbc44f12e133f606585051eee16c42b487f119fa1a0c6e44f69845e0cd267ec0cb0ad21fc47bb85b10a0a33f434a8dc899fb032c2b487f11eee16c42828cfd1b93342c7a84cfd9b92032c34d8cfd1ed13d7e59a8dd899fb032c2b487f101c614147bb85b1083237247af8f6517ee024c67e4f798dea198a7bbcf2d01961a443448dc91ed314147b44f75934e253461189609b93032c1b787b51b913dce52989769ee31dec1c28ac712ad3db61c2839512ad032e2d880ca9ed703fc5e74f5b988e01240dd4f578a16178c2cd40cb81961414764cec90ec13d4e64687609e771bd45a14ddf919e240c4b5897312ea25b472786f5085a0a6468f85dd0bbe217c33180890c5a377a761c6f31685048619a8121067938be1de896a96cf15ac6f94ac382d20f923a6c4d90891181e703861c88cf221c7b5425f92ea0c2c4b140c5818a0102094c3bd12e5032e23380cb0252191c5b3850506523b0c3598f371eae097c56286070a523d4c72783bd17d5181e30486070e99097e7178ac304be3cea7abc50506523cdc3598e9f10f23d4c157825f0a523c2c561814d15893b0e379870f1c9e2d0c74f4b678a0a2d9a3a6c74d0d652cbe4db898b165e2662712c5e9158a05240cf873f0e82187a5f4c0e70a510ca62448e2485af0ca43b0412981961f047b6846706de0b5c33d8be90a0a107c580876109ea3b0c17d82fd13ee04a42b5835285af032c3e08f6d1eb6119c323836f0d4a141420f8f651ebe13d47b781290a4215ac7ab860b05ae005c62d80151c9e330474f83bd107220ec01a8cce85af3d9c2cb818500fa097c16b82969eaf1f04562861f02e23d5a094c5290c46381c09480dd023a0cec43d80429edf0bc419f831c9edb10742334f6b99a232e27b4cf690ec13d7e7b285e91ebe16727b4cc8d05f60bf442e830b10e53d9624485e50b353d6e79683ae9cbb1d7c19e8ab91cba010a065c0750a0a032a5accb59129932ee1b08cbb06b9032e0658b679d861d82065c36f0bce3d940654a21802a05347ad807c819714144ed8ac50af61d843d68b6701961c8c0af80171c9e316c510802110760e143bc8af10d8632e43bd4f658bce1edc3d54e5d8ebe3956114833c9c5f01dc0a6809304dd119e28284669b0b307c0f649e785a6252a233c9e70b7638bc66e8d0b08ce11942f48d850b3938be4f385bb1c5e1e2c3c28f2306fa18242e887f101a23d440bf848500fa2f8c1448e5d0de61e4c7904b35817e01024f3c5050b62279c2f48f410b3a119c2328d8493cf279c7178f650ba2179472a869d08ce16c42018cfd0a522cd47a9cf67090a3cdc359825f1ea53d9e35882bb0d6d39567178f650bca279c2d88e550d4e119c20c8f67002a005c7278e9f06162c044394f678e3e3cdc359825f1ea614a27b2c5b11e4538be2d885e71e82167423384650c36067c7914cfd802a38ba59ac6f30f2626bc67e8b349c5f316c57b80171c5e3a7a7b1cb1b01253a8600a8ea09ec33cdc0494ea198b62bdc00b88651d4200827afc0970e5205227aec0970e513d6e391825f0d653b0e17e8ec29cab1a1c5f48d0b08423d043588e5500f2) (ReplayFast.packedGroup 6 0x92612480cb0ba23ca62828e259ce20d9c2cd848516d2376a6e1cf8b002e1c3c79b4249849217440368daf8a0a01ec2d8835901aa38947808e589adf16947b84b8194a625ca2ccca5310b909262e882490dae374a262c14f1ce229cc0bd861e849301b42628ee10ba2032c124859912bd21ce2428dd68b3326b42c8824d0b3239c403e89fd029e3ca443245998b2209942cc8ac70b4a27f42ce8f6510ca05545c042498ba20922262cee10a0a17442c886990af616c41ac8f6513fa36bc0aa8271052e2e044358035107221cc43a883b111a18944eb8ac70d8e32e445a879103360efc32e885f098a17822ccc75f0d661adc37985990f2a0edc1bd49e9860227a46b780148b23122c7c58dc30b21369e1798da700f93ca61368b3b1f1a1aca793c20d01152e066e180168493032c124824d89e22e02124cf27049209346e64297873e0b7414b4f2785e636f414b807d1ce2053c06a89fd06f209b4020804314990a5e13281fd052d04d61798dbd0269284e17f8a129e3f1bfc218865c996b0f2c1e48cb49def275c4af4dd39ce2374a776c2631ded3b8603686a31dc21b5c3a18745117239c42b3862302f21fc2773c2f31b7a3792770c0cb00da27dc3514edb814602941f14149958a03542cb8ddb02923bb265bc015196d12f625e865c9d3737945f08ee69cf72f8c3c54de586ea0dcc0a78c8c9bbf084c380808a9b5b128431c4c8d84ca01f25c0c6d5090a16cc25c48b5873222d43bd4b5d8d8e379464c4b2f807a00ec3304b0d877e1e52583c485097103d616680f493ef14142b38f86921b100c58680ca91fb0a1c47e45dd833e05c40e144018b62351a125c07b1cf502b64528efb1edd01b6125806d0b261b64056865112f607742008acb12d1165e0718dda88032434583424b8b2601b436c865103ba10042cb85dd165e08cc349820103ea07fc1258e510b7e1214669807d02ea39442448b5d0de6326c3598ba104de27dc04b8bc71596377a5aec7930f2a17441db859d0a2627da597c40117012c1e10185bf19a5243614886d903f62f8c2428e5091db2d0c4ab45dd80da1b64056440180da164c37180ad0802194410181fb0b7e3944669848517c5100603685930dc619444868785160e0a442df406d8b263a6c2ee84011d361a4c4e1806d12f623b44de89b711e622dc493859312d20b9476d8d1b120a2b1c35d86c316ba165c6468b2f0de61be437b86b304b23d5471c819302c62792597c98b136e26645978dad175d3b6e03688ed080225a44e1850b12f6164c48286bb0b2e3d4a74dc8ed1703348435245dd85e217725b5c56f1389177619f820117021942200c4010bba01b44768b6a9c3703ec0204b6b96d626d44dd86f51e7e1e525b5c59316863a6c602865104061bcc358848500fa07ec2cb85d116d61bd47388d4b1c3621aa74dc6bb1b8d2dae2cb86510d661ac410181fb1106121473880211dfe3a6a200c06d11da2dac349840096d701b44bc85dd11da1a94226897312ea1bd448188930b261e4c2e88b6b12da327c76d86bb1a4a1cca76dc5970ca2080c0fd8e511ce2217424285131d37386c03e4e7d8c8a1b6c6d54def8c5619724e2c5051389177669085dc96bf1aec4eb45dd80da23b43528401077a1e545af82e51935027e482809f143d1006119859312f225ac4ba89730dea240c46787950f26066c2e8840112da10b442f85dd0cc618b41548dee8803142c3b082fb05fa217406a840118d316947704b5f8f2a326c634838b120a1aec5af48ed80da164c36888ed1cfa194410181fb1ca2122c70988790a261d8273ec9c312f61b442c9896905ca0e2c328896903ba0c32476c59311da1b44328820300da07ec728848500fa388e28280eb1f21386e0a6859c892f1f5442884969a9f05b46a748ed80da1b447c5868b0d1a164c70d8e2311da2d0a71cc38b05ca0d6a711c893120625e44b58973128a255c4b688ed193e10b442f8baf0f26198c3ac862b033211fc0598b609c3715ec2988e2311de248c4da897912a626241de8e1b127e01243ca879714f61c042f08e211db5388e2bd8e23122e25344b089731c362b1c482838708cf12842334e238a16388c2f18b430de61ac424580311d3615440838f370081388e476894512d61e4c3ca819b1206233c298857b1c3624bc0248cf90bc22734215845899f3084c67c48ed8de623b25f5c04901e614f40c78118892f115c22c849709d129e60dc89e48d5b14142d88b668b27190c065406d815a1aec32285930db62eb436e814f05f201b43498e7114f20df4356877913851ab63bc89b512a636cc4dd406d80da0be47388beb0d761ab44e18cfd93ae25a2356c7c10d5a26d44c489bb132e1bd42168d1f0ba233f2356c14f0d7633f42e88881026b0de4356813499fb053c2cf8a73091205ec7934beb829e0bcc6de8f2914f30de453986ad0ba204d609a85a10ebe14441bc837504da0edc78f4a739b5e167c3af86ad06f1164e36880ac86cf39c45624315931210b44cb40ad81960c5432883670b2624342cb80ad0b7e334c1d3807d090a04d471c40ad85223ccc0568cd2921b1a3439f890c8b273cbc3c24377879639f2107c301041d0d9e55282030b7d0c5606583770b260c542cb88790a263e3c71183671c0206c474f45978a2210022c9c2ff1bae09b47c9848509121acc0fc807d0e52))) (q (q (ReplayFast.packedGroup 6 0x27dc232876506b2067c4f04f05853a14142d88e2513c2342c66e4eef8616257a770c9bb0dea270a75fc9a90dea26ba74dc0991eb9397e4c48b0f132d2bd64dd89ad1312270c57a89969c8f080c6394e258a0a16c42b485249c47005c78244a58996129427a4e1d966a2382702c28d051e0c8a6fcc573150d374e6e9897a9bcb06b47774b07802a2c1a6e9cf7712e92c4e7ba89728b7f14142dd8b128b1b16fc2c686e118051bbe37781f90ca1370e10186509b5f299c3c5865105220eb26d6c2011e4920961e987ac853733045658e4e831302d41ef83e1053606244124da7820e2f3a6c8c49d1b5933f64af862512c116461a08108853b164414e8cfc9abf39c4723859a99fb164c69086a50a0a33f47124a219e6e28840494d4b975a2eea67ec1ff18e532c676383d318b5320e44a82890765308635e8dc68d3b1ddc3bd83851995164614e869d0b620d642b38c21033e1642610c5b113c1149e7808526958b2b146ed81a91e012eee70086b311061942486c48912190a7614e806c966f0be459b4bb9922e388c4834b37879a37e47334b07802e00644324adb87a61e9a539c3cf1426024a4f0cf23125b14142ce8f010a590ca6245832890e70f3470e458b83fa3dba07ec0fd00810a763db870b0bce1e92107c6f901160a7439a40bb84ca083c4f0887880db162c03689af136e189405d88730d3921ae4bd837f1e4117ee7a88dda8b1717ec03680bb0d3a162c2da89a713521bd45a1897110d622443708749029e29ac539486b8b6a032c56d8bc88bf7162c49680bb166e01b434e85fb1772224428285670fe227dc0bf817901c2103c5838a0510d524b605d806d125a1a725dcc6e10b7d083e132820e96d70a44147824e966f01b405d869d019627da583c961025225cc1bf82e5061e034464181848bf701b405d869f0d3a162c2da8b0700f239ec35d8b3716d607740f98a1d0252352c3cb85d101aa16740a685fa96d70eac7b74b378b6a01e473d83ab00ee0bcc0a78e9b1b4e29cc15c826d0bca17a47294b078b6a2244065878b0b6a357c5f1878115b713bc583490d9182374a3a5ce5f1ce1162e036858b135e270c05d89bd0d7a33f403680bb0d3a1f043a545978a0a1abc0748b6b0b2e39c22c8c61b08ca27da2c5c0bb0f8201b434e85910ba21d2c2c5892d161226a23a5c5670b62141435687f10a4a03ac2328d7a8b2316c47a289f68b1726c44d389b513b22582262cbbb1e550da64978a53127d05264c9844f132d02ee05d81490a0a16ec1b4837d1c0a1d0c3a580cb098a25a476a82e512f62c1c5c544c5898a052677080bb029217942f48e9f05b61a644c589b70bc6266421689c30ba201b44d786250b16347c4868ac90de613dc3ad859112d20e5476a459196ce14940298f0b0d760cfc2c8492d8c4a21ce48689f68b1717942f48e9f0b1616dc54f8e708d5f15bc6f945979cbe032a2c8c9b70c4a18ec5dc8ada88671b54439414988660522262c5b512590da63c487430f15052605d806d135e26dc4e1859106fa0da477d83af0ef61de428285a50d7603542cd80cb1c2605246ed85970de61abc18d88791e4e076a1b4cb3706d21d0c3a2829509890da606a89fd10f209b41b48dc30d66055439f874106f6068c30f4b3793860df459b45918176270c036859112f6371c35d80cb1b5e3ca22c8c0bb0b2227f406a887904da0bfc1b583790352053c45c8dc28b23270c2d28a5312f616dc73888b9184209942c8870d0e1e083c74f887902aa31ee17f8378984309942c88c7b041e21e2597c2b906e92a7e45c870f184124b636980cb1cf6357c3a58b06817710cc05d489786fe0f7a423c96d05ca256a126c1690f390926364863b04fe1de209ac2fb108d02ee03680bb04923b8434c872b1302269c46f8913114604d44c7842d173a03bc68f879715422b246798701076e065c24b87570eb613f43f087eb0cc21f2c3fe820d038e32c4087833b06220cfc4af40bb817609243cb889700da3b8434c813502523cfc12687930de608cc395857b0c4a2a7c5978e23121a24b45ae8aa10f261e5c1568f531ae730144ab492d8b6214142928ddb01d622e403e814905ba3c2a09ac5b11eae342c6b940bb912e09240368ee1049a04d434c85050b62364449680bb136935ce2d885051ae502ee4b3892311de22cc2d8872b0f261e5c55087011e5e154c2b58997127e10b45ce83c10a6e125c05d87eb19e6043c01187ca925b1a6428285b11b2208cc395857b0f261e5c1568f2f0aa615ac496891711c6229c4b08991127235dc56389d7094232e475f8bd70eb62992496c7930f2e0ab4126872b0c4a2a845ae8a9f1c4624b46bb8de49c47029c050890b085a11626f2cb2f04661cac2bd8ebe925b189459783b7046623fc4ad892d085a2e740cb8089092e0be441681111bca37541be879c9b23032c6858d91117104d614b8134912f09247708f331dc20924711869912b226244c18b5d1aee25644c4890711a6225c119872b0af62a843c987970e023afa711c297049a04d67388ee71b4e01f41b88e23026a032a7a9cd771d7f0e5456383c1197202240b48ebe9e671a64602896a849b1b54065824c898b131445c42978dae0a5a797c5050a490e361cf81fd05e60c721b3c6c9071a1de2124c24911721b5c2e8806d1dc21a642828e7106ce166c0b98d0b1bb5) (ReplayFast.packedGroup 6 0xdca766c3511be13aee179831f1b9a03ac149807c9d4315644e54e698ebe329a5fac5490a9a17f42ff80c700822f3c3918bf49ca31c8438d844889532eb4328820303f63944254807c9c471ef46a34d838032388a4edcbcf1572276a662cbc307a633125cac67b1b0501c60388b950e65357e6928b729a6707ec326444787f6111a373c6e70ea119a633a86689a0f00547c94cc597861c6c1ea88f496f30f5475d80151dbd27de1138ecc8b230bc419a859106792096391882493b733045268cb68d531be404545e79572387a200c03916f1054e34282248183054c06085e70f6e100234dc14d198919b6113866c84a7013c12945bf87a608a417d833c85b734cc47f42c385b60b0a060c5e702a60d642b385bf01821fc22dfc5e706b2054c69085bf0a0a16c44ed80d50d361aa420189f70122322e2828b1a93ef2ae400b80451c3e3a82354c9f702a51a6e04b87230d521a6a5d4c9530d7a253a1b7ca391359056603e836f02b124b62808e6891e326b454c89b48d37025c34d81588d5301e403b88f10de2122c7b045278d262ea2233c3d31d79049e27584d30c36049c23644618cf23e721abc46104a5054e2f383571e5a24b42f385b101aa0d6429385051a0e0a742338d5f02a61b74486809088cf149c2f38d07053a24b428285b10b36276c2df84670e461aa462d8e4f19822ee63268a2183ba287a233c5050bce16c42cd8d0706b23c043f8856b125a322c29385bf13b6121406a857b1e822ee45108015002e393c66080211a362b1c2338904944328845d6814d1ec53d0662d8a21175a053458d888c9a0f179c2d8850513b60d6434d815516e924b628285b10bce03541ac892d02a602445fb8d06952f26244cb8a971359341e2f385050b62276c2cd848509ea0d64496819f0c3615ac06a8f411a0d24b62f385050b6224b42d8850513b63f4a496c0d51e8224b2683c5051a0d2b5656a875c86df16ec370836e9faf0bc45964fd38d362dd2562c17f0f3d2a0e30f856b0bb924360fc864c8f3f299c03e878b052219322fbc37f1da9164e00787888a4f3f4c48685f70a4e16c45e1850513b6167456281a90b263eea293cfd30bee2f0c486879f0a0a3d042d88a8306b2154c0d68526921b1c6c2fb83cf121a280447a4fd5935a259c6df89529fa714142d885e706b2276c06a8bc30352111c5468e1e9fa326ec57789528b7f1ec42df4fcf999a25e27e6c3fb0cd13f2e4a989ad12f2308c4b349c595b20cf20c4c1c903111d2e2b885051be603a41a7874b0ae20d3c4e280cb0ee13f262b684b694fb15b453e4fc79a161ae27e2c4171899089638f8224974b089c1a38c5117493f0e38f86b891ab0d3c46a4e178e3623d21e7c3cf1c2d2b0656080169f83136426e86689f7f0adc15d866a8daf099436b86b288bb117430d4bed80f22fb27dec4d709a62b9a7ddcfb9151a283c33549e9965e27a2021c043008a19ba7c9c019002e3e4a7dcc66f17fe19a27dbc71d15753ed626b84d30cd13ece33584db0cdd3ec61a78a1a9f5f0f441e78b749f5b22e435a4fa19f4224fa7d5c26b13b93ea656c837a850b0b7c142828f06e53e9e00f8c4c9f4b25c44b9897b12ea113c4bc4fa384ca2eb435b4149829226427d0c9391276113c49b4f9f9c420f827cec64f0526192a57acaf513693e6e1a88bf29f3326f435e89ae9aa325844b489671aa2257a7cbc07900ee1bc27cac2bf0d71244e45188df122627927c9c045008215427c8c20b18213e3e08083491eee312a597cb2f06f13e360bf8cd29f17289c5468a5897630d1c5d84bb5868e2ed2722c5f50bf2005c7224f878f1612e45c54f818522082a7bfc29507692ad60808ab49eef2a3419c4edf8082010c19c443385e609b47bb8edf0e1a005c0aa8379086636f27bbc70f04d63b7a7bac2f303f639e27aec07704062272072c34f01c93d56348834d1cc903961798dbd1b9a0c7c10180e500f93d4e32880cb0c992dd655c8bcf05f22dd27a8c2f9066937be2178dee9e9f100c22b4d339a6623ea539c2cb0e691a6e539830102ae37ea13dc5790d3609ea539c72304d629cc24586b89e8b10bc2054f338f2e1e4c1db86f3142505260a4898e94971a445254eb988e21d8238cc3d30e3131fe1a28eb88f6715cc63f47198f661c643d34875802a006400b88749e5f0a3c3a94e55802e0bec7788e5497cf15d42798be69e230eec6664b7f8f762dfa722c5f91e2108ae1e9822a805f0bfc0174ae18da62b8263ec2fd1c892a8e63e8aa28dd31ef43744e018e361ed43d285e70be21e9c0d88a8d0ce623d415c86b91c0212ac7254b6598862d92692c0a71a4927a60ab89e898f3029463c4ba798862e9a5bfc56916fd3c4e17d8f809e0f025c7834f0f8a063c3a754c5031e2508ae393822a9d130604744402f84da00ba10ac62d0429099e17f826682633aa40984e53802e394a72dc3cd1cb513163af84c4953f01dc54f4a738e4629ca740c2e51e9d1e7e3cf80d491370bd444d4d878a06361a5eec5ed17b92bb61178aec91530bd474043f787ee22a2280c2950a013cae05180a507c9085637c82150cbd3ca637c8e0f0cbd3c9e37b89d09e4702d465d4f2184023dba56ac4fd15a936ee0fd8dba994315dc65044659ece1192785c7b50ed53c160d081c288cb220c35b429d853a11944f0c5931c49119614e8f050b62)) (q (ReplayFast.packedGroup 6 0x9d46748897059632cc4138823001a204c31381ee802b00d474f801700320054022802d0bce2bda01ac019002e00545e78ab9006a1bcc3cc4035805a23d457b402d8032005c00a8bcf157200b474f87490032005400b81e7005a3a7c32a8045007e29243cb879514f6360c07b82e1114238ac42a806d006a10b403940358caa00b40f38015002e006474f8a490f2e1e5453d80f705c22284715885500da360c022803f006a01ce0868874806b00b474f8073196e1e543808a7b0032005c00a803510761e5c52480f705c222842ef8e2b10aa174401f8839179e164443883590b621414356856b0b3633047f38485199e056444642e1805a3a7c38085d10032005400b8073196e011441d8035179e153c683855b0abe13dc285887510e21d7448880490cae176c24b40f783ce01cc65b802d1d3e1e54170865b0eb6006400a80170e021e5c2e88a491b0629ec32a8045107600fc01a8ea9114238ac2ef853b10aa1f8405c806d0ffa03dc08688750b23012424b42e18eb2079c0168e9f0032005400b87970ba229246c18655008a00fc3308ea9114238ac216885510ea01b408641df8eb20b9c17487cb08fe1fac380865e821b159c6c7402d979e0304488802d09f2295c450402d83be006400b8015021a219431282e1198200b43ae42e19ca60a6e3d8807518321e1a086c10d03bf316c5ba80c1122201cc65b8019002e005441d8839006a2f3c55c885d14ae228427c8a3305c2169c2d4838503be164417883b716f20f7c1f080f506820b1c3ed8871036e1f9a0efc019002a005c42e838500e632dc0608911107620e401a8cc1053600b4430838703be1d743f7862b186e32ea170c019002a005c2cc410d8f622a8a039c017003200540228ab9021a2c1c7538af70f120b840398e9f0032005c00a802d1bfe0c0c0608911046600d44ed84f916ea217414d837f199a1d7418780b50f85276e03989db1d3d27be11e8760821b01cc74f8017003200540868c5b13de371c4f849ef85c2043462d80731d3e22d400a8017003208cc022883b10722ae4363881b0d7a1f744158e1f15ee18944f7838513e32dd442e49ef87be0b5470782a10cbd04be0f184ff0eb904360398e9f0c6e01cc74f8019002e00544f8802d13de008417080c11222011441d8839179e2ae41be830f07be0f8418680d10596078c09788711ace04340db8a571142387c27c853b16c62bda097c1b50032005c00a803f179e15ac09749f18b8a33040398ad31d3d27be2e2807315c23a7a170c0731d3e0b844edc8a1179e295a32cc6591ec50b8600c8017002a276c44683b7179e2ae4170833c93b701cc74f80c1122213e41db82330032005c00a8035179e2ae44f7885d070a371c19d8a4d13b60d1414d802d10e20a043ae8d671c2e1f0c57b49ef80e62dd474f4861907620e4563802d072a275c2d485a7061a0a043ed40738032005c00a8bcf15721d24039485390a612842d5478d89f2175461289ef0a6d01ce00c8017002a00d441c883b00e6316c66787898466276a039cbcf0032005c55c801500e61d261db83bd16de2172039c017002a00640398021008a2ae45a9867314922bda039c019002e00543c480730de61d223c4c3bd1fb501ce3de801903ce1e3c03986d3157e1ef42da806d0f1a1d3c1be8e268e93006400b801516863f6a039c017003200540228ab90d0201ca32cc7490f11079e32c8e9f002e005400c8b3700422f3c55c81e70f332d0c42e82f91f1119662b487b50032005c00a86591e1a218232cc7991142030448884f90f6a005c00a8019166e008441d8839179e2ae470b8af716ea289c42e8cc105ca308c58387b3047621d4438804915f61d741bf862b0cb227c46b3847f033b04f40db83bb0bae03cc0ce49f1885a174c68f47998aba005c00c8015008a2f3c2a785ed0032005400b89f11d3e2cdc01081e7008a2f3c2a785d11cba0edc3cc4b37979e2ae45138cc1002e006400a883b107200d43df85690eda1dac65b868910ca2cdc74f8fe905f21bac19e8c5b076e333a7f4c019002e00547f44b378032005c00a8b371fd3308c42e463f8b8a18fa7f3c0e7038204ba7f2c4ef17f53f8e2e285289fc313cc2364fdf8baa2c227eec5670b8a32aa55fcabf0d613f6e375885c9fb312cc5c34cb18f4a1e9c2f88cb09e9317442f68f489f7315ac6534e65919221f41274bbf8b862efa719c2f11cc931f62a381af1f711886028847480872db422182270cf63ecc4fb8c7d00860bec5d18e331b4d05f630c862102fa070a7e6c23d0a513ed61a38bf29cd3141c20b852d0a021942254c50313fe2fdc3b08aaf13e2105c2548e689eef15a43f848459f9a3ed44224d5d8e121d3a50ac5ef14292e7e2f6861894bb0d2462c8a5d02023a8417d84d9173e3dda631cd8918c60dd22c9c5c50b2503b62ab85031aba285a05fc5030a5603b405f801d142e1d342a64fd38f121e1a035c6bf00d53e763dd823a8f131e2437085c89f2b15a45a74f93844e28a2215c4270856274a73bc5eb1ced3d8e3c38785074a17225d2c685174929e61ef83e1058e29e27b0cb051f293d060a4899884ab07cc10f8254924b0ba449248798a0e142443c4e139c2615a4736c0eb06862aa456f831f0c8e060c2974e1381d601dc3af8e13082e395c296413781d60d3c2b88e6d026d0abe16f82af0566) (q (ReplayFast.packedGroup 6 0x2c6c04840d58dba39c436c8513175a03540868c8b0122053407083590fe2182c1d7869a8a271b7406a810d0a0a27fc5fb8090882b3db43bc4017882a005a086c5050916105c08645118dba39c4288801b0a262ae2288c6dd1ce2322c0488511157110562998fc284330fdc4b440d581aa2eb40a786dd1ce217a42f280150432122c1808af68433060c77f85a083072cec74e8a1082ef0c043b040d5975a053c06a8b3b13b6060c2cf848906ed03565d6814f04320c0436e80d502ee024428081810a2627a20bbc0d51e0612242d1817702ae01f420a809086030bfc18045979f6e0052208c411012111a6376841f0b9a12e207dc5070b9a17243708c0304c62d442464021804208ec2b880fb0af2264a07dca43137a14c40108e25133e17544de8349149a329a010c349143615c41a487710042191c1a689630d2226f418580fb12e90d360748ef481f71c0c2b883490ee20084321869105f203ec2cb40219f3a0d2450d84690e0615c41a487710d4200844de89bb1a1623544c98b1d0699235608080ec869b25d41de8a531c5616947bd899e804326f44dd8703136211a43af85030a121414283851f1326267c2108021069a175403c8bed043e2bac60280ff1ba6056c4ed45798a063ad462a446984f611a4572870306920be407d857912c60d2446a8921079a1ed43d487a70be617c45ff48d5872a1de435d859785f20d243818b2d11a915e63818469185e264c1a485791552165c4cf8fb1137a175452649e393c6076a617c2f9069215e408086ad1bb239dc1bb446988d226f4521c349143511a65728773118a15e44ba830b12c62aa41a78a530b4a03a4521852f08d204da572c9bb0f7630ba07dc01b01f6376246ac09104da2d44359872906ee3362381ce01137a024c4c98ae512c623541a785771be201543a58ae1133e03bc6004087810a021c3814bc78cee3282572c23b15ca2a3c70089bd0606097c1ca834905f21de435d8b2d163a1424048822d04da0cd45a8837695cb1eec4dd4aad89aa28422b2c6131649024e1a4810101261d7c556850e81270d242b28c551396024c5e38ae4812715944e5844518aa06c47c78a0f05f60bf404943319f763ecc7e083311d212b96758854717451586341843d15ca143c2b042578d0a0d1c12b4a8f8ae23b322b0c561151d095e6b48257051a08224e3c3471be10d361a689c6863705fc148831b075939761e880149ca709b43af81db0c8a2d425d2c75f174938667d089409b631b146d84e179d86255a59bc50f0a662cda6f4c7210e4600526c7cef1088a2b9a5bfcea30c3928a61108a28888f0ae466d84471f851ee65bf863f8f7218fa091c1230675360e4cc84f9134935664d7897b18462552691c3bd12dd033e06780909a0f1e9c0d887a4820725ec17289688083040c0204cf7869a0c7a676c9910baa2672660cd59133515862b08683087a33b426e8860996f3b646a141cf8c5a1d740e78660994f26f44ba899f0562264a647cb9107ae186c04c84f498fb2c04412850f17f92e16379889494e329c46308b85002931ee2218ed285ef0bd417b809098db1a2c6474c5b98b60ea41d58a6700e9316e3d88a3480eb172403a4c358be230d2629c34f0aee33ba621c50f155d30d62f9801486030c040484c1989b22ee60d78014958b15a451143f792f618c41fb86bb18da24144e143f7973e0c0c325841f1772270c1fb85bb19ee2b146694bb9977225ea5f9c7bf027226f25cfc3470ad22fca1fbc64b0c9a119445f83f709ae1aca43cc303135e0d1c5c1850510f22e7c5e78c6d13852f3e1818b830a0a21e45af8b9f84da192c5a883f71bad2e0e5028761189a0c0420b809081b3046408d80b301b12de67d9866f0e8e3c247d347418e821cfc31181a50c311c36386870f00292dd623286508347068c0d0833c897b1bdc25e8732880f1f1c20387dc96df0bcc1bc4b518d66135c35b4b378a1a142c255c6b30d7212ac2464b078a062c02287c50f0a1a024257bc3c91bd12b862b8834f01d204ca569c09901360f5a55fc9851312260422789828bff17fc00a4ab98ad221742948ca713fb038404840d581aa27f40484a4d85f22cb43cb8f33076e3b7c07d833694870bc477a831f11c207dc1d9453f868636ec10089f105e2376455481090a7e2c024f8c2f10686376404b81ad046201ba10cc5110431276e1368c7a87871c041e1879491eb392c35a48a18c56314a293c5090a0e024420e8526911b10dc207846a90eb3dcc4df4871888621962a485eb10c3153463e854890bb395c7454855975a20ee326864b0406107c03e483981d6171c29448238e3e336a149c293040d1ff662188a28f331c7438f801481273ac433980931519025628985110121024e0d88b828123024404a809300291c562d287768d03089c34086708e271c5438980148f1317544d1478793a21f543ee886f0d8e2d7438187770e9312645b946ad8682312a336cb9f14ae17b42e381071c31195e2b38caa8ca72d446bd45fb81d635ea2f3c0e90b3315ac7f142e183c6001c011830d02d630d213ac3d307aa19b400a41598182056435986b1174201ec725415981821b6c36e8e4b17421ae2086ce710bf503de3c982ad0f2d01ce521801480db2bec3298456808b1cb41f2403f87aa005201acd23129100b636f8eba80331d1c1fe866e801b) (ReplayFast.packedGroup 6 0x28944ba80e1150e1eec55486770d0625ac17889c7128a108477d8add1b3e077451148d59fae03822c7cb0701c312a42b48a2512ea16944ab858f12f203844ec896d12e2140c3dacb031559163e4ab87b50f7103864bc84a90ad228944ab89750b4a224c48188cf13b225c433b8b031e1625ec5868b7f0b1e25bc28280e08b1f16942d485a7115a1bcc37d858f13a208b43ee827114b91ed62548569144a25d46508f9d0cee25e44ec89708b7b2fdc048420583a20812036c04900da310409c45798f7e004a2bbcac712f112a62de84d10952145e3478a9c895316f42b48a0912ea15dc4b987b512f6145c4a284d112d612a44b688d514863d4c2bc4a4383ba191c6508a23827224ba46ac4a912da15dc2de89730ad228244ba87b512f638942bccfdf12dd12a62bb8569095223542bc44a9895216f42b480bf0a061ece20b8aac895316f42bb87b512f615a4504897512e60bc45548e6d13c225bc7ef84a912d915de3d9857712f51ece2de85690ed627844b787b304761dbc5438973141225d47ef896d017e107c20b864701da05e403e8719065a098c07181da94131a245114719820a03b228bc5bd0d223ed428b80e3082e134432545178b7a134432585170ec116f62de87b514121c6461a87a915ee1e92504c5bd14121ee43da856912e2300c54389569413290c2de49df8c4a2b5c7148cc71c62359c4ef48dd8a0a1fc471285b11b9116f62b485bd12da25ec63e89730f7e18fc4bc89711126240c4678a8704761db43b58957128a1a544eb8cc70d8e333c5638c9f16fe0efc4e887dd0b5223744b745bd98fa18fc4bc897312f625c44498903119e155c2de896f0f7e2a1c3b68957128a275c6638ccf0d8e2b1c6b083c1077e2dda2dec55718fa322c2458f7d0b7a39c45048a9f0e1a39140838a169917140c5564c7d92e6374c4bc8c2f9f3a1ee2616c37d0625133e27a8099099e181a601c97913b225d25fac2890d652f3e11384910679132626482a10fcd2ede17b832286c70d8c0fd815a97372d7405789e483d71b041c881eb1afd2dfe1e08b9a961b1bf45864af787aa1c5c727453f8f6201ce039853e808301040a280ce95d715ac2948b0301b9133627a84cd0bd62d22572c22d1573056c3b04ab581c63b2a25ec625097902ee06080ba955b038c3b04a5d82b62ae248ac2f71c39168e0ad85a290e30bec55a459f8a1e3d32284c2f50b3d03ee28480fa8a1b143443848798b8a388a356c0c11cb516fe17c8af68b1b0bc435645638e361ac2284c58d0129124675b80e285fb0304616415b8a0e0bf2071c2fb02b5024607180908297052c0484145828a02420a8c15101210416082809081bb037404840db81b602420abc1570121030e0618090818f031c04842fd8a1202420adc2fd012103260648090816302c4048401d803a056a0aec01d02b9006e00d815a8213006c084446b929a24e44c181391361119e4dd89530272262221cc4390ac6153a208cee10bda2f020accb7b12f100360068553001a140c26880d5175a1b6c36c86d117e2107420b841112522fd40bb84491ca20562208c7c102f3171c696817916fd056674780d50db6392c0ac81d90d71003636c86d1137626d406a89a3132e2eb443c84f90d7600345a0853b1312108c2e38657083a149c2b3895300a22edc5b9400d8db2265c43c893f01e203544d189b50da226ec27c88ef116610441db8e73079a25e4233896706fe30ac1728acb06b618b4006446785e21b6436889bb175a03ac0728dad03f6254c48a832288231b644cb8879127e03c407980ef01aa268c4da8a3309f21b444dd892311de22cc35d8fdf1386104439987351bde0b2c4e887c70c5a217c32e85350faa21442484411936a28cc27c892311de1bcc37c8bc119621f542e88c351e9218243068851159214dc2df842309222dcc4a9869308ce11ac17e84108923139c24884990b0521e636c80d5134621e45d64a5b81ce171c52d4879932e13e44da80e70b8e15ac297841d131210b443c8a1b81de2d0243cc0e70ad6171c29784031fce011c22b47a793ae2572268cb9f01bd05ee43c821881bf2eb42e380df0f4e140c32b40df8da21b6c5d680d50d3605ec4ff80df0dba297428185a309a2286a52ecf1503061754526c95d061625ba50dc01b0ad2171c2818d2d1436297461e8eb302f2133428944d18da21b6c5d680d50d3605ec4ff84cb8ba2060e3c98c051e3505ee2b485c705f22c7459685030a1202440b8817b0c3613d426584d1142105ee13682f902f605d40a383730c023a74556417b9676060c26a837682e305ec0b889da9437140c2ab8bf10c861dc24ffc69b01be1b644e18b5f12d10fde36c89c30d1e15b45e783f693e306d41f249e9959225fa462c14716751e9e462868f0ada107402884711f911bb62d2852e8d371ed42bbc57700e731841ea807281bf0bc406f45a38b8e2ae22cfc1fb03b515de3da853f8f521e9c1ffc723186903964ff8b2d0121037e06f87611eaa1b7436d83431cfa36ac6dd89f11bb2032429f809101ca0ffc2bb83d31ec231f22bbc26f03ce1c8435c45138c361da430f40df85e21b6406a8bad0db61b4435d83431cfa36ac1a18a6101be0d664dd89c3132e26d47ef89a281bf0d0c3b885770a7e037c440831e829b267c4a48935027225fa070cce301c10436112859681c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a442e894104c60124284820d15f502ee51082d7135e02ec036815b1c26290c42e876704060c8438cc651082e0242143c0ef0a7501b616b89af07ee262c4aa89ff0cee314c036894081770b5c4d780bb175a1b742d140bb85ae26bc51287190176270c4b48ac70b4a056c20b80dd0a5102ee16b89af144a270c4b488990ca20a4414380bb013e027205dc0770176033238cc2d7135e28844aa83f71316250438c865103ba2fca38cc2d7135e1c640ad89e1882e05da38cc3f71316288416b89af082e086433b89e10ece26dc07187191bb226646c18a1a94430b5c4d78a2513860fdc4c589550ad228dc4db89ff187a2664216823b150e1dac4a0896913c201245b5809d1e9e28843284c3d85ae26bc1fb85690ede140c51b8c7d082e28c658d8718944b1eec55142d792aa0b5c4e187bb048e172c04e8c2312d10b5e61e872b144a31ec3b986311c4a0b5c1798a3101ca2cb403c807704da1bc460842d78ee618c416b4c7b8de6390c4aa4a25944a09b40ad8b1c944b0fdc3188d0b0d6e2adc2838b1c8ecb18c44c5826b1f8e1bcc38f8517961e26da1fbc3f7136e145c51287bf0f761d944b489af138626f461e82f30d7a18942b98a770c720774201877906fa0c743b38d95160e3ae261ec6bd1b8e0272512ca251bf225a2518c2f301ca284c518801b8352006a518c2f301ca09b444a89da944b145c51886950eca091c6ac451787ee27fc28b43f787ee28942b98683169e1d942b9868318790fde2b9868307ee30f6554896887ef0fdc28b4a258ae62892608c6b30d6e135c2464b6b85f22c74596815b1bae09b45a8848d17da29ba56dcc110e5129be1b983cb0792005250ac09b012e18024e9c0f301e2274a507ca0f1b5109d613a8e96941f15b4756841d02b607443274823878206dc75547a99dc226d22dcc7090d65087604d821d04cd0e6e1cd8d151af912be3af8524864b335463143218642080c537852b063e105c17b4321864212bc192400781ae001c79143ef884a0fbc6b5810f08ad10ce3438a90865314147738433090a1b542dc85a10652055a2e7cfbf1a5e1d42257ce6905ed08262e483a90b9e1724533820304120c8c17b82b5882e1942104c5c90406173c53385230ca1054e61a87a881db140c049855d06a212bc07686050b86171c50b8c3d1aae350429540ed86a2140c0498d791a5a08241fa842100f2246459a80ed142a3a540a9820906a212bc3dd869b056a0b5e3b28968856b35e41fa87bb0d360b5c15a8f1885af140c2ae8f34856b36ec04e420981260d446968d791a1612bc3dd85030aba34ac2a6860f0bd617bc03c8077002a1bc4210801f04120ad416b87708ecb270c4d789d913790ad602987670eca088c1278e65056a1ad2257c503095e34ac2f785eb002a157462e876f068e1d9641186a08c1f02a448c859e895f15743b78c5d06a2140c049876501a20d1c5fc86a11c0e11142218665095e00540718547067a0f2404e860f196e35e2307c5c50c1e3f2a3b2c5030aba3512307cb551a6d0d462ae8a870aba140c41c809300a60d44695854d0bd617bc75a801506860bc4554860f0d4208bc7b48adb0ce5183e1118c910566093c0fe81f300fa104c08243518aba2aa42ae85030126014c3b383511d6a149472b8bf90eca183c350476585e23d645b58223043e3aa2307c50318f50d460498d430b8612b41a885eb0bde151c7c543518aba140c41c8a171e0a1d92123c7bb0cb1024e65080930d0a0d442ae8db70a062fe40808ea118ae183c01885eb048e005419d8a0f1b81024e6508d9f01261a826ddc30b1a6d367e650855d1f360154281823b0ece0404307c60f0a9536762d487de9ad31be47934adb85823cc23d2c7a515b630d2683cdcf1a0e2b6c00a4d3792be30844b14d0984be02743c78f1918423bba5f3c2f9163a16540ad8dd704da3ef41bb80151dba2e8a3d4ce5d0f51095627c85d701e614e206dc04f04aa13cc2ba8be708ea0fd406d8e1b0265338e17381ee99b317ac6c34bf98bde2fe2658c66105561972653c3c11f3d322e1a08d9c896701e427884b31af531f62ab8349068602fa065c0cb1c4917fe2fe85fe97b316a45ec4c4189f21d72619c7b7171a30d43d24c038092311a5bbc44301c503162ef8d36803b00740d3801a803b03140d3801c95ef154c2228548947b12cc21045db95421bfc6fe457798a20cd2254c6ff14790c162ed83c10f2d081e312875d14ee0c143bc40e18ad2289204ec4a9013a19dc103895701c23e542bb4ad78a4e12da04ec4a9013a15a44e3409d840e34244a2809d040e255c0708576813b027449784a90c7e25d409c8ad712d52b7e1068670813b081c2548571069208ec04e8cef12ae25c44ba87bb13b225e256bc7bb18652a7e72b852e9487193441d820303f6168a2c7c1b707c5081e2c78207144f147c580420789521e0c2c7856906862b7c178831f052223646d08cef040e007c46a8fd908411e0e1a188d905e22a3c11d834d1b3e0154148813700fa1eec77d458f8686163c2b8823b01d214bc3c1852a8b1f15a42c748d586860bc4513458f89520d0c543858f16021e0e178815b0a3a0c7c56f878303ee39822c7c34305e235e42928a2702b5038625485a50ad2038417883430b1e2354292852f02b603a4513cae5066a289c511c1ad0211235646a84a90ad2) (ReplayFast.packedGroup 6 0x144408c80b30a6a1f1432e880f10c6189436581f106121de222dc0a10b46247c1e3890b0f2617440518c59047a23dc08c80ef0aa6152a16dc5b9078d079e0f382330606322416d81dd0dc631b46408d5a878f18ac49383c71236116c491823305b61b8c0ff8ae28c570f1c48d845b0dd2248a22dc38b03cd0f1e49380a5014e18ac49183c711fe116c002820d12060f3417c87370e720cf437986bb0d661ac45bd826b09aa2ee21e3c3030c56248c03f808100b2020c02b805b03422cfc05280a10146029c6448b7304823cac1f186bd04220e140f883c7103e203a315c7730c56079e0f388fe8c5701fc040805900b6029405180a7191207a45b98f2b07c60dfc36783c7106a21a22d1c5a3166116e648d81a100fe020402c808300ae016c6a98b3e8b4701fc04080590106015c02d81a1167e168c491863f1aa6246a2d1c38b11fe06841198f2b1db60df41c283b712060bcc56e806f03a208c404d82b714dd160620785248a230284051811a88b70294050824087170294051839507c90d7636885b883430d7448d81a1014a028469c8a1904810d760d080a501422b7c12042a58f763f4a0d0c1a104660b6c0f3cc8903ba0bc40ff81e7064507fe1be8f2a83cf034405080a3023603a447b41a18cf2241c33a891b014a02840538c8908b607742018bab0ca1064e46d88ad11ad058e5e989928287050c2d485a70fc5050e3bd877707321b1c3f1406d80fa395c53f400780da30a400340bd8d0226f204fc64b0c9a107c0fa81ff0b4601f2003c06d0ad2309c04f87bb1386001c0a189bd00da1a4434289af01da26dc35e8d83017a25a40a189bd0d7a01b43bc8c2106fa25ec44d82f3165a024467b409f8ad2027c3b741438ad2004403640bd8f76081c4e1409f868e01b2003c007135e144403685b11ea607d40ff8a5c800f389428285b10ad218c46858f651efa33747ab81e70eca2662002c12f017a00141c582e5061e287c4aa838711ca00a4003809f120a353c3bd4005846600141c58cd10ef502f6482838b0ef6128450f82810052001c04f82e5077a38e450681c902c61f8c43381430eba160405e41438502364a05eca1f120a0a041c5877b0942027c01487e3104e1f4c40282e5197602f40a1808503260682002c2e5013e287c014838b0ef6241425082a70eba0a043f1882719720a942c0800519750a9650f890505020e2c3bd84a10052027c6ce838b0ef616a448284a1013e0b9456a8ca2834332cc71c412f85ca068451f838b0ef6334404f89050942287c140806910d21f7c65c800711ce04bc365400787161dec668809f05ca28fc48284a1143e0a043f18827000e0e2c172835d1d020a946594007920a287c140838b0ef633441728a3f0942027c3e987f70fc6209c18780070d7a32e440a8069108616043ae8c91039a18ac61b840d006e3212315c38b120a287c140877b19a20b9451f84a1013e1f4c3fb87e3104e0c3c003881519221f7440b862b05a633a41f283b90226311a651c2a70eb906860d0838b0ef62414250872b013e0b943ae8a3f19a20e6c60d8cf083430e2c3bd85a50f6e328c2f6855314ae18740d08e091a59328e1c5877b120a128404f82e5159628fc668828119721f7c27c88d715a9307e2b5893695ab160427f81c91d0104be1c582e51596306c09740358d3600d2153c281183e324201ac277006a26bc03689050d7a2b144de42778ad200d47da869b00d900d601a82e50a0a2b1c2d2838b0ad2328a01acac713ae1aec1de8e3904b20a9c13b85b9141a2b5431882e506060d5401a8ca916252b561538ac58d2e2b1213bc2a70e562b1c1de8a0d02c6275c25082e504ee027c51f8cf0854f275c56384a1077a28340b182e504ee027c1c58e39061e009c3f188150fb603442d28b87143e072415381ef19221af44738ad513252cc634d8926813f0e2c1728b31013d32a631285810eb9027e65b890f00b6015c040808300b201fc04f891305ca287c660875d09f232a44854cc18c66241265bc38b0a0a1dec2d285291bb6100c2b38d5a99533534696409f813e100c20e8d5a992318cc6aa40bb883a159c29785a501761942642c38b05ca0c3c0688d6711ca2b3465488df007a115c469841d0ace1bb63768ac687db0fb46424c7b881e02a42954c53965a024261ec34515b12fce2ca801481ab03547a94b3b8c52358a503c2e3140d2bce080833d174608bc579801496673da47b5833695e7157c2878bf882cf059c0b5811a9487007c6084a21852205fc03e4a1b87321dea4ffcf41198233b42ea844f1345277e068852e9133173c359477d8a0e14a429280e711222bca1fbc0e9064101b603689bd0f7e15a454383f71316255403689bd0f7e25a43be823b12811df64de80e1136e2b1434489af03d218fc4e18927116e23cc1ca830d05ce277a16bc0bf080628e210cc7bf150d02ee35d877c80db15a439582d7135e28944e18a2100da25a41ca895501760b4c0bd89ff113222fc0e881d5143608641ef87671665286e0ea8dd70d66135c39482c11796362c59d417b92d226bc33b817b19dd226605d801f05ae26bc7a98651083e22641368c1091330b5c4d78651083e288432687671ea602ec00f82fb182209a40eb8335067206b41eb406d8176288416b89af07ee262c4aa806d03f60bd432686510ece22a418e817f0a3e)) (q (ReplayFast.packedGroup 6 0x1e1e01b80570f0d077e02b803703bd145602b80370a291e3602b80370f191f1601b805714f1164601b80570b211f0e02b8d848803015c20047bd80ae317a3d7c03700ae301a2f0c057006e178224bc057006e125a1d8c057006e0ec23d2c03700ae30da3c4c057006e333a3b4c0371b711c4602b80370e211d9601b8057184913fe01b84fe8e2f015c01b8d988e1700dc63c46e5806e1eba371c05716c51b3e01b8c948d13015c01b8c388d0b015c65c463f806e1f1a315c03700ae31122dcc0370f95168e01b87c48a8f00dc02b89d08a8300dc02b87ea8a7b015c01b87e68a1b00dc02b87d488ff00dc02b87e0811300dc02b8088888f015c3e9435180ae1f8a034c05700d10cc602b87de8653015c3ee430980ae1f6a16fc05708fd08fe01b87c2832700dc3e7417d8ea627e416f41458672288c19a412f8e161e9208ece571a5904667788334822f1ae426a84aa821b1a1c086403d8bd617bc00a403b93fa05140c24039874618da01bc037032623ac11e84f71a4d00de01b88f30182236c01c830911ad00e601b88f3025e238c2f68af7198900de0c988eb006e00e401e8119118e00ec46b823d0aa6045c461811d11a628ec0688b1508ad04762a98bf9025e238c21e89f319b2174400a822f11121e4a08bc55317f2231c09788e3162e14d408e810108862bb400a80e3123a0cf44658331079219d418588ce807704644638037007200f401d811d1186349c27b84f9022e236c06885b10fe214b42b38403088d00ee01c817d118600ec4698d211802236a01dc12f11c600ec01b803d1d0e077457d845711ce100c705417d825e238c01d8037007200f42b5823f11a605f40ee8afb08ae14ec473840309ee19d45f8889c847f15ac09788e3007200f475684f70a7505f601d8037047d047601d80371a7608fc46581dd0699046609788e302fa047446b8b17118604644658a8b1d2e0edc5a98ec4823b0ca4469812f11c600dc01e845717a6100c46d85b106a2230c1a2811d0ad612bc6fb4351807a0ca44698bd311b616c401c853b09ee00dc22b84031a02045a0bec12f11c605f454588cb0232230c1a28df70ebe0b8c17c80e3119e110c1fa837f000a301446b8ed511de17542dd88da8233064c19488d30f1e04bc4718037007200f422b8459022e046420184e101a206d41a888d70a7a2f4c2e888db0b62377430f86810f810d462a98b0b0a5e3534477417d83260ca4469878f025e238c01b8039007a0474461845708b2045c20184e101a20d4422281070a8e1504585817d002a2c8c3e04351807a235c6938bd309ee37ac46d411d806e00e401e810111ae115c22c853d17a6100c27085d111b615ac2d8861b023a14ba194c12f11c6089c343849106520d4421d850d11860d146288b328a1b235c01b8039007a159c5e98117194a236a1a8c12f11c61a1c4e44329825e3e4c4714193825e238c1a888d30d0615cc5a788ef01c2239c286812f11c60d44469869b11e61a0c1948d21141e1bcc0c943518d3623cc19488d7006e00f41a885d511b63d3c7124351807a0ca446b80390a790ca609788e306a230c41948557151203b21a8c32911be04bc47187bf0f76157447388ef13b2168c465868306a1168e194850d91be276455488ca865304bc47186770652140c2d1876917f21434432833115da038c3358e990679168e09788e30aba28da194c12f11c6157467742418d122942097c24111e60ca446b812f14e114d62f58c5688b70d1443842418a6a231c097803b006e00f4120845b152a198c16288e711be1bcc368874f0ea61a2c46984e108b114d601d8037007a2a5446f845b11ce1a343688b4b11a63d3c672441b8dca106a1e3c55519e904be1e388eb065208f40978b01119504be29a88f30652235c32a803b007a2a5446f86630de624a417c80e3119e04bc1bf800d139e281a29ac45b11ce1ef419488d711de001423788ce8a23105c071445b807600f47bc43c7871600ec01e87bf08b50ca61948511078e234a288c03b007200f4330875716810f1e01d803d1a420f1a22dcf7911cd111e22b88d2878f2a5446f438b8d36001a194c8db061313e469342db95a60f5c160844684230bc411381ff9d2e0cfc628414784da09940a88147090601f20f3c09914dd06864cf863f1341054e3c48996804b015c012803713c9052e0758e14814f0824296841f082e2f8c5db40a58f6e30cc5c6871702a5028e2938caa80b7052c03e405780ae016c48d405780ae23fc795837f12060e2c375892280b7015c47f838b1246029c02d40a1866a30f419e4057814a23dc178805711f60cfc05080a3023603440ff831e81030cfc04040a79a721bcc02b88fb0142029c37a8917044e19cc54884230d0e116448340a580ae23ec178808380fe2c02040c6931c6501fe48481f302b5016e29f892680b3038c20784ae80af029405182db03ce248c10886f31e560f8c1c58385076e23fc4818a1300ae310c485405785b6079c49183c700fe020402c808300ae016c0d08b3f1e560e14481838b11fe084405180a507c60edc05082410cb62f4c194890e8423029405083c705b6079c4918241041a1e5410888f7076e0ef41c5890311fe0bcc1a08334842301fc04080590106015c02d81a1167e0f1c16d81e71246116c6f78793014a0284120821119121cac45d80a310fe) (ReplayFast.packedGroup 6 0xc1407b8546817f087c73c406f829a06ea009c0bf135a05ec4da869b012601bc49f89c311661efc10c80130eda3cf44a9823b132e0c5451c84031c4a054c38b423b81261efc3b680bf135a05ec00982191e7a15a403782d7136905ee0708092826f1aec5f34093817e024c09b856101d9053623f880a826f04dc049806f119605ea09bc569138e024e04980bf0d3605342268136829b08ec4a9869b017e26b44e189b50126377c0a686250f5201bc49f88b31532343c19389971e3e37bc01b8c00864f1a6c4e180bf157e15b43d4842314d62d2213dc4e700d2214211dcc29012602fc34d813781da0d62049c69b138602fc0498abf185238942078f770a0a16f445e8f18812702fc4d689b50d361ea422680ed1cbd01be05f806f151e1a6c480869704f6024c57a406f847601bc19382f9117a04da193c69b0f7e3c6209bc13704760d246508571064e140c62a89cb0202312c26c83390aaf06c454643278d3605344da80bf132e0c9c3df86a0864f1a6c4e186951fbe26ea037c69b069202fc3a582f101d20d3447081d1123a01bc4cb83b71ce504de11d8349194215c405f86830cfa01540bd874b05e21e0c074834d15c204dc592856511c223f400e86130a0e0dec2978377156e2d420bdc0bf0d36270c68482f917ce3e5c7bf8ab90f9209b406640bf8aae15a46778677017e05ec2b988c315522de419387608ae7155c2b4834719dd155e05f869b0aae1b9c2b48fb51e323cb41ac455785f21d8405f869b0dce14141ac42418e12378a05fc2410aae19dc0bd8093017e140c58d45578a062c6c62e85570ae618145c38b030d1f030c55c457394c2285c1a383431f8a04120bdc4710d1e23341a1856d02f511c634788cd0ae634f4238876a8463074411845bb879a284a17ac2f5149d14764108546875f05d400e438b8b7e00521a7c75f161e10b43798a950d6608344f142af993622b2152c13301a21474328878b03ba30b2147c5cd0b9216ec1318a42848f0d4441641e7872a0c4c6be80d10c7a100c37640db8d32036a0d0c8cb0d4105f634d814d829a001c3b1889f02fa06844d18d2303ce1e244ae41e782fa08644cf417d82fa053404e8007069e252469182a51346069e1c28c3e82fb0df40a6817d029a001c691834f12921d8c61f81a082fb0ebc003814d1a460d3c4a48219187e267a0a6c34f029a266c12389a303ce25740d389d9133e1efc4eb86bb051e0f2c1e4870d002a13b4797817c851f091c4d1814d1336079c4ae834f13b2267c4eb86bb0f7e0be40d38bed051e1bec157807d04ca362444a8a43003a1c3c69442af848e268c0a6899b03ce25744eb86c70d92227c0af8685158d0a3e17c828f050a0ed40ba85be834f0e2c3df834f03ce257412389a3072a275c35d81a7076e0f2c1e4870d002a13b47138752834f0be43df836b06e60dd4132826b055e1bec118833d034e1c3453a80148df719f46ae438b83ce2574123838a83cf0d0c0a6834f05e6266c12389a3129215a43b787bf133e1af416988e70df60c7c5b781e718291bee1d08b850e69184637d85468717267c0a6899b13b2268a12bcba51636095a1a7c14d13361a6c2b48007069e1efc3dd899f1346113c4e3899c869f15a4786414d871623bc0a687bf133d05361a7814d0dea18421a7c14d069e18465e3899c869f05345cf88f30caa2d0c04e834f01bd053649a8b9f129223bc028814d08e225fc02487bf133e267437a8795076e2d0c04e813915f607741068f510ece2cac57744718d1e15b420e847108ea18446bc414d8cee23bc3df8b9f0f4e1934681814c8f4f1aec2b48cef11e6268c1a187a681bf037c5b548f38f7623be4778a25134523be4778569150d05360ee814c91df2ed434d86e7000e1dcc4ae8a4d11d7275c35d8b6a91cb150440c8216838735ec0e18bdf0f8115962b28df288cf119c49f42fb97ee314a10cc5690431051617d8144896f3ea452c40bf82b6155c4728fb5096e105c58080be896f038c0828dd888e3107423884b691cf0bcc1368ab8869f15c41a783f691cb239420b8c7c91cb140c5188c7c91c71ec42e548df8bfa361a46dcc350f59235e2818cfa91ab07cc79248d385e2322a467c3cd138a27ea454c0910a510fde07483f71152056a465cb0111aa056a463c71d0d711dfe3bf8be91121095e12b8c2900a51abe4618ec88697105c18041338a5e14ac2e486ef02b5013e074834b0ade013c3578e6f026501fe3af807e9187056c2818019845a006245dc81b0fa9227637989f68dcf15a450445598a963a246ab40cf81c60cb4067428d80ee1b9c146889c82f73ab428289a3141e1bcc2b089970c621c6c456817a8643140c07483410ab20c8244dc33f1c6500fe1e9803e8cdb154c336488981d62eb243fc0eb1b8601f2438c36502b5219e559871310cb347400a48639ae625a241ac56f0a5d207e2a989968837080419f841b1b99205e6de8b2e8fd705bc34247e78a0a278237cc6f914e51f8e07181f703fa0d0470d8dd88fc316e42a047df93d226723eec53d06111f6e4ad895d163e25620a1cf410baa27fc4cf405780ae050a153c057054d1f5602b8cf08fa7015c7714037806e015c4e947cf806e015c6f647cb806e015c6b444c980ae00dc26447c780ae00dc5cd406b80ae01aa203c057006e101a170c05705c110ae01b80570855))) (q (q (ReplayFast.packedGroup 6 0x1c544d285d109221c3c00e898d0e7a30144b782f90f2603dc5bf8773142a1b0449a856b0e9612ec00a81a5035606bc63181308e97195439587448e7b1c544d285d1092200744c6897f180a25bc17c879301ee2dfc39586c10e7a195474b89490e9224d41a08b3309761d123a4c715134a1744248801d131a19543c980f716fe1cac66487458a1a344a39ec97f19e6227c4ce87df173a10b4550875709fa03bc330820d05be0cec19f89488e1f268c38a89a509221744602870e814b02944b74715892204be3db812e89231c544d28c35133e1b041ff873d0f62268c1bc896f05f23eaa1bcc3790922252239ecc6113491cee5098be10d051c9e3be80dc8e2b1b041ff85d1180a25bc37dc2f90a9b284c55c45438e9e18343a8401d8bda26942f5803d0d8217443cb8d230a86007413583af85f229bc1d7837a803b17b44d2801d02fa268c4ae89d70d761b0401e85d10f2e348c17c85eb07fe3af419e833706a60adc114855f14de143c2a68bed11e9150e360803d0bda26942e887971a460be42f58543067a0cdc15b8a6f073e0c6408e45438bda26942e887971a46150c557401d803a1bec4ae81890e1f1bac4b746fb8dd200762f689a50ba21c3c4cf85ed134a00f436085d105f21bec19e826b00391bee1178b0913391b0636083d30df51c3e602896e8df726942e88afe8d830edc2e88c350f2e26921ffc6c107fe2692376c95d031225ba360c6f314d51a8627e875c89bb323460842c1858206c426e801486971e540cd8625161e02bc2ed85e0828f0e743bc86bb0d7a266c0ad834b0ec1016e1358265028e0054240848700b51a56024842d0b221c0467c87948d271b1c194467983e62522310c1690d0915de0ad8a6d06d915ce31285db0f8d15b66c887ea86b7266c15fc69315ad08fe6f7823f0cbe071c31f8e0c803b0dcc1bd83a700390aee17c82bb057e16fc1b983af067906261aa81891a462694002853f134506261bf83e105ca0c3c0b28dff15960d6c0c48ccc8a4f20a416a45198c5a16e2038cad100e10de6060878f000a371c610895d0d760de41008651144e36b2248c385113e0b4c3bd8d1b0ae611862e3868486f3266c06089ae840b0bfc73c4093840a024c2488760868f1c4c6f1420581262c0433c841d0c9e31340ea876101271d7c2bb80930cf2149c34a8205068e15b41a94347883a118454f420581261074230856f153d024e33c8a9d068e1d7c33c8a9d0a4e1074230864f0d2a08146d485190c4215dc06888bf0a0614140ad891919aa05fc1bc80930f720d4a049c6f30e360d4c003809302fa02745aa88ad12b5188620e89ed0e7a039c31045778cf215dc20e84610cf2193c113822d040a1a5e0ad8b008d2b10740ad81fb0c9d1a4635b86b31d36135c5ff417980f2154c0bc468f82b61a3c294468382b61494294841913fa01f21b6c15b115107661b180a70a421942063c089106d00c649487ad0d660db428186b30d622eec0ec8031082e031c2a8434b8696281a33ec625152a32c447246678806337a329c5290a4a039c20f879e8c271cb43e5818d87be06341f245c787322b0a2b9c6c30e9112660dd83e486b308cc2b98499134e0c0c58983590dd626d21acc4a103d2229c1ca86c9061a35f418982e705d218f40b683310fea16e406b840506b2260a2b9c4990b4a269c2b981e91afa36fa2b9c37d072a28b44da4499934e07a411988a713620b4c2e3849903d636d4121857302de01a442186131b7e31ac31384530815184e11981e9093207ac6da857313b21aec68889b48b8f26c416989a70e721af42e389b48ae7383c2b945c785a607a411985a50e6e2dcc35d84a10d8236d46438ae90ae7229c5ac83131c22059410d8819066115c600880128aab0ab428a43598ace0d644d384af83d2079a1acc555136a348425785c30b8e395c2b38359083a042c181800512e631cc13281f91822056c63d44af8aaa26d41ac841d02160c0c2b386570a5e12bc0ad8cd50ca224640e9817f000a15c22aac5c50aa915c61bc89728aab0d6420e8567054a195a1acc6d906b21aec18189b50aaa03445aa89730acb1aec2aa8cd50eee169432b815b0ef20df44ed45558ace107438a852e86b315bc20e83590a27299c073813286b326d4634856f083a14bc1a3c0e717590a1e40d82791439027e2aa8ee4806b09b41b58bed1485004604f8011134e00d44ec8579136100d601a8286822f27644d84035813e1594181877311d5004604f856906061dcc00887bf0af21dac3b78565006a027417c8b2d163a056c5b5826d11721cec3a281170b8e05c42894287806a0272008c69b000e0044185809d013e0c0c3b982870a0a056c5b5826d1f2e3dfc06642878d36001c1ac80118ad22ec42b480110d36001c04f8773157e03b40a4842d068e1dc42b2817d028613e40c182f91c560edc14382448acb16c47128f770a0a22f46e4409f8aca1a44268809e8acb1b9c34d800706061dcc185809d01be1f9c71245618612133e1828d610a7911161688db0855f0abc4ad435986162c7404e43498baa29940a6858510020502193c36b04da006e00d8378845708ac2ff42d7864e0b5c3d643278e4a1c9c757803f002a2e8c333850f1c6a2ddc2a842d7807e363c222850f1d8a154211dc0b502c205020bdc653095a133a0a9ce2b12b5004e6178012829b) (ReplayFast.packedGroup 6 0x2bc31284a916ba3754033896f0c620be444f81990ef61de42d2808b0d0a1aec1db83c102be171c1b5837506e6151c29e82c504ca016c418882900fa0694278823309721a8c209875102a21c320ccc44f015e18942548b5d1baa227c1cc83950f8e0cc41a8895d078238843fa882d19160f8c49a82d500920362066c06712de0be43b0815b04da08b4066837d14de052e7de88c6819b019c4b7802d02b609b417c889f0ef61de404586bb076e2d441d7833c805b019c4b7803b02fa18c44d186eb019a2e2c016899d019f0be436f876102b6230c6eb826d0d4e3ef41bb8f12805b268c033896f019a0e9c01d897f005a1bac4cf888b003a189437a8a9b10be108c4c6855318b2183c69640cd80ce25bc4d1888b005a257406681dd007625fc375899f0f161aec055894905f202fc55c40cd8f161aec375899f007625fc0f58631113e35fc714863b0c820e4c3ac862908120cc418885b91cea034c051893481570b4c63581e9169a2dca016c06712de268c375899f11160be401d897f07462a946458935005a25241698c1703ba39d436f814a805b0e8c19f802c80cf00ec4bf889f031225741788c050156019c1be83850702322c4d1888b126a033c066880f06121024442899f00d6139431c864116e60d7a067cb7f1c4206644c68ec1022903361de8a7b0a7a34d4442899e80cf0ef453d8c0516860f841ef818f0e160a8429e87cf105e20c4403882903760334033830904f2206c1398b890c75019e150806708120b54610872f0e5a35c42d684a3084a11f2066ca7b05a61a541d840ab8312257417883bd00760e0c1f081b5037224d42b583410106015459240a380f215ac073852f0efa1082045c08b10361de2045c8b5177a1a1201dc03b0156028c4cd899d133e007406689a30d7a113c10789a5097a0de44b78b7b0de637a4577808b030e1d5447240cd8ace26744cf899b019a033c72b80590a3604c44d2878b1e7625bc5528b8b074e09b46eb8419112a1a4426b852f03b60ddc394891904160ebc63f40cf80f601dc06789a3111639d473d83a50dd9033e00e844f134a0de44b782f916f60f3413286f30e420ebc4fa808a819b266c4cf80cd0dc20a5414589a3089e033a066c99b133e159c00e8e5700b203344d186f1089e2efc4d2837912de2dec1e68de90d56067c1bd40cd9cae1aec2b386df11220334098c15b0b021a0a066c0cd0a5e036e2018c98819b2da40bf80eb13b61bb2051c0cd0dba028a067c9a506f227ac4b740a3807602ac4cf80cd0d7610744ce85671cae028c32b852f1292056c067888912b9033e0c4896f15de1bcc37a85bb1349033620e8567019a395c32b852f02b6034432881dd03f625741528a631345033620e86510ace07740fc820302b625747ee8cf51346034453140ab8156339c4cd40ab803a21e44d1872b007626742b3844d113e189405587790ef61b2436385a50d0a351c45a81690b8e1edc14f89a50bb60f0469183bd0a820224420882d0f3a03340f4823512ba022c0d787911e6503360f3863d0816002400587e507d902ae00e8879134600ec4ce8625089a227c1be838507320e5c1ca896f12ba15b43bb86bb0d8e0c240348843015618f4205800900161fb41f640ab85f2322c49a801d10f2268c31284f30ace227c0ee8f6f0646252402880eb015611d47f088730846269454c86611962176c11a87870782163a055c40f0832137201dc03b0d0200ec00e8879134619fc2b384f3111a1c24338822d02b602ac35d88988157371c0bb896e8077024c2b3801d133e02ac06785c500b200ec4a482d30262036c06681ab12de348c5a183e30de606d433984630c3506ae0d7801f00b2267c55286bb0e6a1bcc39d867308760dda066ca4d0ec2056c102826d1f02082c03b80cc8263024c4cd820d045a36d40d781e912b9036e4cf801d05462bbc5b88b430d7613844b7861b0b2a068c2cb403b8ace171402c8687044e00ec4b7818903fe257201dc2270d0e159c2e28059003a00ec5c58bbf083213bc0d18bc51d2500ee34382110b8a036c01d878a81b7089c3438fb28077089c343856700b2024c00e8a6f10fa0a2c464825301b62efc03e810d165a09b401d40db834617745978910819f1e3c0be899f0126266c00e89f3131a159c226889f13461f0435e89d9164e25742d282f1035e187430c8c211b9608b4275896f1abe068c33c8266815700744d280ab13460de45be896e81571ec459e401d8ba200742488715134a04c406d899d0cfe13cc0be8a150d8230144b782f90ace223405584d9183200545d1833d066e2f3c0d5828502b6033a142c0dd01220d4a06dc13109221c544d2801d142a263436083ff0ba230145bf8aa112de03dc17c80db04660a141ad899b0d161b442a1435b8ba21c3c38a89a5003a2a844c68b7f01ee036c602896f07fe1b0450987930262227c6ea87870732159c3bd85a5035e12bc4ae41af82b616041b640db8a1a216c044882d035e2574098849112921a643878715134a1cac2e8889f067e036c49a8c0512de106c4cd8dd505aa36043e341af929204c4248870f0e560e542b3835b034b1dec5ae8dd50b560b542e341318e1e1c544d2801d131a174444f897f16fe03dc679873d12ba0e54098899d0fbe10b4550875709fa198416f8e1111c904c64bf849102621d2434089488263)) (q (ReplayFast.packedGroup 6 0x1a6c003801b013a0ef4715801c8287050c00d809d0026008413b825312b5050e00d809d00260e1434d8007077a2c1c4a38c3f13250086010814301da006c04e80130d36001c1de8385034200741588a468343006c0a1856911b900860a180ed0ad21a6c003801b0042097c0d08aa88287095c13385690036027400987730d36001c14a88d90ee20ef43ca87970de6174414e81430a0634ac50b84c51dd610d448a8d791cae170c0fb82631b561aca14ac34304ad09ce00987730d3600446a84267812611c2129c253160e095e00d809d0d36001c009830b1eda250c4b182d3077a0f7a129c01b013a1a6c003855d01c2294454086e70f7e297c63e88770966350c6498b4882931ac44e7848317e201f200dc8bd0d36006a09bca8f04ad006e00d801281bf140c17c8b2d140a041200dc77305f215a413980df138e03840a48137129626a41298aef0de62f9c4738ab91f2e225400d425384ce26a20a4c569138e024c33b8aa911862e0a06fc5690ee605247da80df0ad2282417c84d111ce2ae43488508829300441398773000e00744af89a7043226a40a4894b1b661aec580815b11ce23e45a882530e5105264af82191352269c0038c2901da3f7c0a4427388de09cc14a80e10e06232c4b1813713ad0a563b9846f000e18c42b882951aa225842bc87da852b11bc3b98273000e18c410c802102860d0c318800705f22c040ad88e7028a12dc34881d1076e1e6c7cb8b85063909ce003844f0e5611bc318877304e615c46768d51160209e6799815a84e71af4318856905f2099c4658c8b069a03a41cf81dd0c82395c5f242678e561dcc17c8be70ec23e5c0ad8f7f064d094e1e482ba846b0ff433280c9067908466b0814c841f009c01483128037006c1b941ff813a25da0f7c007138104c62e4813083571c9c7e641a583d236fc5ad830d02d601aa0c7c8fd13d5029e29680a7083e192473d41898dc60ba4350417d893e1ef207cc393159e359c07c40cd877a1c2c1ee8801065209cc66140a58b1a00fc08085fd0871022e17485b880cf143c1368b50809722443c08d6c80771b6414781fb1cf6107c632403996a229ba01ac201168a2e5425a88a4805b0bb42dc401d806a257401d897f031225bc01689a5003a0be43568b7b079a2634379871b133a10b45d78e490cc500d601689a5006a267c01c896f06f2238c4d140398096266c01a899f005a269400e889f0072268c35e8b270ef20e5c5bd82fd0ad9012e025899d005a269401a899f007625fc62d89a306f225bc179801d0d5a2dec4c686f3085a198c072820d1ee9012e01a899f005a269462d89a315e200ec1bc896f05e6227c3b0892902b607ec461867b12920b4c025832301d208b4467404b86fa36f43bd848f08c100d601689a5014a00b44d286e913461edc00e889f070a294c04583b70f5500b606686550096019c169803b12fe2c340be83b71a460be401686f30a9900b601d897f0096019c16980cd0caa2c340be83c1005a266c00e8b7115de138427186bb0a8220646238049126a15ac0a8895d006a268c445878b0c360df44f8417d9ba21e5c53d83e3031e14f42a0880710323d6a066c04b133a1bd43c987950096267437a806702fa00ec4bf8d0f07820efc39582330d4a00b44cd889f16e22bbc27184e50dca1aec2f0883f10be10b46f787570eb218fc206864d168202cc66f81dd126a0c440a8895c80cf00ec4bf817d1342012c016899b129203344ae889b1b5a0cfc33d80eb133a29241df83c11a46019c1c6898d047a051e2a9885c819b252401d804b005a266c181818912de00d44d18147133a29241e080cc828f2c7433d88c2819b05f44d08b0d007625fc395801d0dea1e4c033898d047a17842a98c59161612ec2ac40678dea372c216885f0cc618b44724035809606244b78303113e1dcc6f08789158e275c1db86bb0d8600d40a386848097267c016899b00ce25243e6895d031225bc37589a3007625fc00e889f019a24d462c8345131a2dfc3c483b7077e2fbc4ce8c9f085a14f40258496819b267c016899b00ce25243e6895d031225bc37589a3072a00ec4bf889f158e1de404584a1077e0f0406688530d0a16ac29e808f0502215c4e683131082067e0898bda819b0e5403181b91c622f5c3ce82e7105620440f74067933e00b44cd803b12fe019c4ae8151126a22144d180cd073206663bd81b902da17020a8c56b06820fda066c03b12fe267c033895d05e200b444f80cd0ef61ddc1be8397191624d40248151066201a442088510fae2f6a0a8c49b093e31c2066c03b12fe0bc444f80cd0ef20df41cb87eb19161f4c24e8c71126903363ba84a101161a142d583c1011e0b3414080cc80cf00ec4bf802d1336227c0c4896f0dd6268c56389d70f121aec25083bf0782019c34285ab03ca023c16680cd90b6305c40681ba80cf0e5444f85c702da2d8418987f90eb20ba40ee823518de26742158660805b0334016803b12fe3754033896f113e26743128b5d095202bc227815106fa1dec0458685078205b42a3853d106220a40d28afd12ba0e7c0cc8f330f220d2a0ccc15b005a2674227803b12fe02bc31284a9113e05441be877b01160f0429e88290a8e20c40d28dd516ba1a140af85a50ee601f41da857716ce154c49a869513190546016899d089e267c0be803b12fe) (q (ReplayFast.packedGroup 6 0xdc4050444b82ae10e2220c6750e2636943348d1d15763c242208b98825b00543898cda8247187c30c8e93025a048a1fec54f07fa112221fc67510cd106e1f6841587fe01f21fdc47309b636321e9c29114422a7a003c0e3000e3d7a1e7cb170e9a3162195c301002a2b047df832a876b2af420d8866872f105c325438d82b6304c00f81d103ea0a7c064437b91862c72195c15706f50afe1048b1c84d3106c1c68014846b116c7a3801c846315bc53f422589fe0cc20c8c0250322025c04d82f10e462cdc3b04191844a3b1c0c842259bd2041c52b41918a062c6c17f40c9828a032419c40758d760094178871b0d6601d468e83d319b609a411a876080eb1aec38d86b30ac60bc47638c35013a00545bd84d31f7a2e84441867305120cac18e40258016009403a8ec703221aec2b183fb090e336c00a41918a7e259c0058dc70ef206444ab837d013a09ac4f540758e36002a012c48b001601d44af80250e3627da065c2250139009601286bb0a36250c01286bb001601d44af801b12ce1c6c2b186b3117e032c23084a70ca1032e38d85f11d1a0edc61f80cb1ed9009603a895f0462250c1698253111e006c5778b730982139415f89670eee1de42d48f6d072e0d441808761102a13dc11e815b038a07c41218c8708a200942eb8536857f1ec451a837d163108c6005809312b1064600583cd007e255c3928dcf1b8e259a03ac00b0e3601d44b38c2112ae072c0c8895a839717b41a98a01079e00520c8c01b09f2002c32a888f0f1e1c6c03a8967164e2bc461086bd00ae169c2d4895700e221b403483291096072c3838547193a175c692853919e6064467041cb8532030661a8b7a80eb1c6c3d88dcf01822be2005c53f00ea257c097896312ce1af44b08cfd111e006c593863b0b4e16a431c8779097a3db41cb83090662002c20281cb09fe168c3ae80b916821ab44ad41cb80ea25844af812f12c6259c35e8cfd0c76006c3aa81cb152a3104211895b0bda34c2005c3311082357c205800b06bd01d609780748257159c15f407580ea255c08fc53f00360f3417c80cb0e4237a4596817702b60dac4628bed076a2eb42308f3880eb094c08f882500ea256c11e855314ae2c6c21f4075911e14fc4b3801b12c60e1408f8a530b52169c4b08d1b06a2209c6e386bb0b4a20941aa80750a6213e40958959091a10b442f857f039e1d6465d412b8036159c20e82bf0cae01642518b030ca214bc5ba823102b62d442258461023213bc5fd812b053d047e0398961003617442f685f10c1218143d0860d12b62c0c246844b12b2107415f846d023e014203ac6f3082a1ec436c807517ea28d220ac967082a17444b186f30f5a0edc06589571eda2ac46e344158922159c24886f309521aec0068bad0696159420a44a98d66128e20e82bf11d1124637989610036256425184910bda00c2251c4a312b2258400d86dd175a1b6c246895b0bda395c08e84cd1b2d128e4b089590036154c248c95b091b13e4564448b825e258a21fc5ff020e04142a4843f00290d1e546834689131cd424d8736857b247415e858c890b0ebc22d448384d60d6a001c2e700050d8e5ee866c824f1354093405b91f2016a020c36300810d4e2f5835288fb01dc7d144718af618020aec57b02b911862bd848c803b168400e445b8b36007221cc59d0039055e0ab801c829f053c00e415582aa007220dc5f90039104e2f4801c881b179400e44078bc600721ffc5b700390fde2da801c87db16cc00e43c78b6200721d7c48900390e362fa801c86f3122c00e4375890a007204ac09500390b86285801c8413141400e41498a0e0522001c00305c105ee291817a824f15d409340a7807e399a036c56700d9010610480a6806f038c0204001800200da1b6c02b080d0d7e01487c285ff00f4754409f8a62027a05fc2ff017d09d63438274854f00a4153435b85f229ba10ec09704390d4e2818af6869715bc52d43438ace3f9219dc5071f710b061a282c0864f140c1e343258b9a3592188c7b11a0d03ee07d815a8583040422d850f05810a16735855705090b061138df70676038c2218ea505821542142c101068a0ce2003c0070509033e00380ce8387001c0e1430b800e21d217ec00719690986003826085af001c77e42c3800e2ad215dc0071de50a8e003887a853f001c1a9429d800e1f0214ac00712a109de00388ae84e7001c4dc4267800e26fa12fc007130d095e003899484a7001c4b2422b800e24f210cc0070d4907de00389b283ab001c4d541b1800e1a9a0d0c0070d3d054e4b98a9512e1036e06d852481c310bc0708dee8287056c048836d147a14aa076c979135a308c4a940e199621c12060c0c1167a06c461a8a8d0572387c7e183fb0955035617c81210649016e359805b0d61032e17c83cd01873eac46d409d986a2f0a037c26b07920b0a010c0070f8205ea00dc0c10039004e11582d6802337441f18a7b060a01ba003c0210432004c00d809d1b8e006c04e869b000e004c01080e100220ef43df8ac50ad21dac35d80cb04a6054c00e40218ad200847da8021018603542b480130ee61a6c6d08a7d149603b47a040c3804215a400d80c314fa292c46e81a0826f30844d340c38042030c06ac13704e5030e5cf80218ad200840a181a10a0a1fc42d880d516061d840ea80c28343) (ReplayFast.packedGroup 6 0x9bc7e386f3051e26f44c581bd0e661cd427287ae851f22b43ca83bd12d900ee007802d002e00046858ab707ea007c01d817390d625a201dc03b02e617540c1403b908e00ea0b9c76105c600ec45686f319b6302a01dc95b189e25b2000c00f0b8a005c0008969020617dc4bd4001802e1714007803b005a38ac5e980011c5e10b4094403b908e00ea000c0170b8a1d8476482e307ce00ec27c8e2b17a617544568c0114ca1d747a1842310c603dc379862916b600043d1892a8077256c2fb896c805b171400b803b02e60eb444882890f0a0a6c2968eb5005905ce0bf81750a5a342c00e403b8b8a3f4c0638d0b02e600ea063c23508b61824294400f802e0d540078b1d02b608f413681d306fa2e2c1d38895091e033c37988ad018d074e136836b06b60edc0a58e2b131626bc1a789b6836719642e286170c2a18240d940c780ba26f44cc89af128226dc0de82550c4a3ca406381d283671e2c1d38b8b19aa14846ab85bf1f0e120400a83cb036504e609c8e2b14922642025c2af12d1003e32c85c5001e012c73a41d38272074c14742638b8a235c67f840f01ba039c192807d0a0615ac118889104c61adc3598b5108c2101c4f984391d363c02088c111036a39d42018c3a85f708240ad823d05a3175479942318cb208c43bf8bc88537342c35b4133880e0a6a07dc133080603ea14dc20904b7343422d41ab8ad61714051877d0cb239d44488b8b04b606ac2ea8f3302b603742cc41ab8b8a15ac11e8a050355096e1ba8505049f375c06e41ed8a4a194c20f86431791075e2978403036904c666a81d702fe0e9448c813083af39d44ed807702610326272873280970824245814f1a1600ee75a8438801f08242e28b8b0a0e282c0078d05003900b666a8438802f005c5f185cd005a0acc074803b074615ac1ab852f1a1611941a6402d802e012c01640a7867e093a025c2f117c617341d587b105360c4425a84b106c635ec6d1861f0be217cc01f80a717fe2ff47168109166a14b2016c2f1002e2f8c2e683ab075200b419284190ace01b42bb852f165a1ba436f8319019208b40eb8690805b221400b8be30b9a00ec24783a306fa0c0c17d831f0096221c214813b037a00b209dc933125e0ac44a0402d8a1626bc4bd898b13320eec1dc84f90a7a02242a08b3b101e209c2a183e505a20b4c3d781ed04b604ec714802d06c1150e29e83db03720c2403587350a2a10b4458867c8a170f041df83bd0a8e25b44178c0101e21e32214c9bd077a25d2025c04b002d0c7e00b8be3091e0df4443804b02720a3c0de81d387be074c1f0428f926638ac4a041d3836e142a0decc0f1316266421485d317a104e64de8e2b1325012e5f185cd074608241ba8235041217342968505096a393200bc8d3051e18dc73a80eb0f161b4c36f86bb19a6172c09c856716163f8c29781af0412012c20183f911aa074c0ee80170c8226bc4d4894b1b66269a0d4c17106b613ac60e861a802f052c2308017037a061456c81a917450a4e3ad8586827304e4147c5c90dc20a3c34b41398c6e334c3c586d30d7639d4075807902720d5c1788323063e077419f81b10526007c72c86af041208f42358a1d135e3f7c4d444ad895a13321abc0e90ad6179c1ab852e827304e41d18542856703a415945438a7e07fc0f783bd05f6095c5808e2b04110bee178850305f62c2a09cc5cb02721714442853f0ace1e2c73a8cd304e607bc0d788390d761b7c075801f11aa0824025829511fa2bbc6d986f303ee1ae47de84608273234c11582f104be221413985c51cea03ac191831f03ba0cfc09c829488a315dc03e435787f22ada18dc5630e3621120eccb2d0b7a0c8a020c5031d9d00ee36c804100760e8c5f1831b03b215da122c2f103e60912159c4191069093e178876100ff140c0ad807f028b087c0a24245843e04d419c824f035a0acc1eb42219a1612d435b41b58e56159c2e2815b0ebe03ec4d781110f161aec64c864118d626dc0ee895504421a1c0ed86ab0cd50446181815b0ebe13dc1be80bf01a214bc20c8b8b12f6040c5658c230eba07744aa8625136e088434381db0cde21f41ab40bf86060c3c1898afd0206077405f895481f71b6407d898b0ace107415240fb81f6334c1be86d903de056c11e875f09ee114422a84570a6e14ec27085d101de04441f083e5076e0b4c4aa8245171d04460da81111dae186a228c63106060714211842d085210944db8ed112aa0b4c61f818d0a86114457d8243041a0aa40ee82050a82040c317875c8a87155439b45398336346228dc22d0289142e0dc87ae8a0f08242828cd5003a10e42538eb48a0b0824294852d0c12129c22d43f78a6a0bf4579417387ee082473a8cd302e6342c29644f1888e2162271c01f14d2284403c846084a3093c128869900a513761ba86b689b7053c26b8a6902ad135e1bc86b089230b8424841f583ea088410244ab9ece375c00a80950826116a23ec3af08fa375c25544d58dfa184225cc71d0971134635886d706ea01f225cc3af0d6112de03e814f087112ce36183288957106c04a84a9875e103422d44a390ba039c08e449186ea116a245c14f0039121e1e382090cad11b67648b011636319c15a444996da19ec784864a866f3da46d3833686e3315c67385531a5a2fe458185491c0e1124276861a8143))))) (q (q (q (ReplayFast.packedGroup 6 0xade64b895b09f21754532814c855b258c35d8709055a08240df42af89e619fc2e742ad92c625a432a83050552256414d895b047a154c1a98bf9002a0a642ca83b1077a255a154c70909e619fc44c42a582de18ec6c8827f0d090a6e27c8e2b115a03146fa82ad0e890a3e2a384d5139a3272144cb1d012a0dac136814b06ed09ee3ae8d7505d209ea0edc15f17b20e7445c840705c21dec00b81da84f701a418488510b4613a4202842708a9065e2ed8d7704de1d6c0cb82790f8d065e2ef8797032e2e7202cc4fb09fa016213cc39d17aa1dea02cc0690612210c2d1840b00b109be05785db1aee1d746ba80c505d21b8c3e3853b0cfa10040f48e3084d310e4131c14f1172005a0d5c2e1080e156c27981ab0c35097665e8796849f101c1708c56846b1c2433f8c090ce210dc11680e3012a1d82118c40705c2152a114c45b06f2033a093c407024d07e62b3847483db0b84134815483b7169421c4155890a10e40aa801483af0aa463b41d38ed20c220e6c3530aa6140c4f9855882e7129c230402b914214643ae40298a1e08b457381730cd6151454581b0804f00ac01380291622223a0dfc4d7155906f617c83f6836b0b941bf8caf159506ce29a8af28357177421c417f82aa104c21c415d82ba27cc38f803c82e710f4339415d887a2b9c66d850f007a275209ec1bb011d02361f1808d07c104d61658e0f0726040e2448102826307a46ba821b1b6900ee29e81a511ca1d5401d8e10824f0b844ea412385ce2392090c2650071006600c809480d701ac64c411188260052081c27b0e6d03ee4d38cd70ce6089c0d840e79d2e2a2c0d682da81bb0b8422d40cf812a112a064c71b0d66158c18d8d3f0cf6387c45f82b501c62b92045c2e7011501e609e8f1080ef0ee46a4405983c618f201dc39300d5002600483f10ec900b61ba801d002f136c0aa870c801f0d1409a40018a7e22142e280010a062c2c2a98bf90a4a003c4e5853507ea005407180dd0452048415c8017094607e40ed40178002003c2e285530a0614944e583f501c62fe429a801516160374114812118aa0a141318aab03623eea007c0010b8a154c28187b500022c2c2a9850317f2381c00b85c50a4a003c0168cd900b2103c00a80c70ba203440b9803b1aae041403b80790305031e22e854880f310f45148f9115cd00ee2818a2b0996152a016c01700022c2c2a9850317f2381c00785c50a4a0344256861b0ba200f400b850302e61e4c3798fc703060adc3b08ea501c5003e5858cd50b8a154c2818525001e12b430d85bf007900062e280170002159c02c802d02b600ec20e852f0dde01e41a585131b5e01f460984ef03a211a4090812706ed01e600085670b8a00ec20e852f005a056c00b8f8d123100ee01d8257005a08240f785d500f200ec12b81ef018e00b201dc0c9005a08f400b815b041213dc000803b12d226f44d7810312f62b2c31a81b4819300b400085670b8a005c06482fb12d226f408889ae819300b411e815b041217140008567002e0b444b489bd0262075a016c0010b8a159c02c8760801f17142b38fe3046204c2000c00103de095c00782090baa00b403ccc0503fd00b60ad820905a2095a007c00103de171458e800f03fe0ef412b8e2b03fe0ef41398b430f2e1bd42e886d919a607dc242844908d9003e0ff83bd04ae1714007856b0b3214946858e2b0469003e0ff83bd04ae38ac01640018002003c104815b047a032406780c900f215ac0078001002e25a44de810312f60dfc18780d101f5033e14785d50de6060c36c86b11a7e2b9a064c0790ad6003c11e815b0002171400b80c712d21b646698dd7054a129c5c540c78412028e2ea827880f3003c0ad81c5047a0824000801700f2028c4b488b7137a262c4a0810312f606f40ce837f1ace0c3c0638c4080f31d7c00b86d90719003e00085c5001e01e42b5833b0b32194c29280e301ba039c323841f054621740ed825d02420f5c0df8c8e80f3003c00b8079014625a445b89bd1332262c4a0810312f613e412a837f159606f43ae8d67061e0734063c3ef0c7e151c16583b9112d028e00085c5051e1b6466986f30d621acc69f8289160a19cc0c18791027101e600085c5001e2a8c06383791d91003e00085c5001e15ac0f6400f8002171400b86d919a60e945c583a7083e21740d9852c8003005c000800f09ee1d7c104815b047a01e401d8969135e040c4bd837f11a21d744aa8625068a087c4db8135067203fc16d4079847a056c10485c504da074c05181ab171622544c589af019e1bcc28b400f800215ac2e280170b321494073800f112239d41d682890535003e2e280010ad6149468585990b261dfc3be824e8003005c00780010412056c11e803b12d222dc4de898b135e2504081897b1b8a06f412a8acd06fe2b2c6b38c410ed218cc36783090a8e1394165873880770a3c5e985d50de6108c57381828003003c00b85c5005a00ec1be8b93000214b472c83e700f21bcc1478969116e26f44c589af1282040c4bd830d1b8a359c0f18acd0b72168c03580c9066101e600f8d0b1f8e273c4608b05174209bc3c0809b012e13d423881228003005c007803b172603440bf80a90842000201dc00f005a17147e98e750f1601e40af80770d761ff401d80d10a5a14a472c8617003e06140ae8097030e) (ReplayFast.packedGroup 6 0x2dfc3e3815f073222d445c877b076e16942d482f90412005c0168d8900f900ce0138969000633f44b085db015e250c663888f06aa3db447683bd194e22d43c340278002000c4da862513863cf44a9896711663f5451c80af0bb6009c4dd87a915322924549879307d2066c0ef803a804f00044da89531e7a28e424f86250bb602bc35d89670e56009c4bc803316fe0c144cb823d078e101c00b84388067143443486cd07220b340478033016a044c1214027800222cc01383870f79000e00080a1135a000c0128ef9018200044d68ef90e3604bc0128655000a1de44b88b470196072c69f80fa8183000409789a9135a252c00289710ef230fc35d83b70b2a0272050c003004a02844ec80c081971a1c08683d101950306050800301823034069801301f30004211871b004a006c4cb8d3f0d722f4412c85d117860edc0ac80f785ca1f42069c71b08650306000872b004a254c79e871b01da36d41068e1f0cd606c421b843b06023ebc055cfab013902860508003004a001409789750e36275c35d8595018102860008003025e26ea013c38911a1000e000822f004e000c4e189d9135d000e0698003078e0284104822f000a02aa069c22f004e276405040ab92e205fc5af81608143009c001822f0156034c22680f71b96028207bc001078e08244cb881f080e096a050c44d078e08242988b0d16fe022441380bd02fe1e6411382f90ce634fc35c80a10039034e00080ab00060f1c0138209045e262409389971b962c345bf8089104e03dc05ec00112f23cfc0da40ab8002000c1e38027135a1cac4598209045e254c79e8f1702fe058435d8fd518d635fc05587570eb2207c2b5856716b6299449f898902d6034c20482ad03a502ae0008953135a3f5463587590806277c5ad4003804e08bc607800317b2378402680ab11460ada055c02700062764117404d8d86169c3bb40038002009c0268c0f045e26b44c4800303d62c3418285410a8e1fec055823d103e00044cb88b3044e0b045fc893f0f3219cc07c84231ae20ca2055c4f90baa22b429b86f308461e8a001c001009a26244d680270e56303c117865512a63cf4233810b03d62c3418280ab1b6a150435f88190006086a026c027045e159c0268687017a27640988ef91146009c117898f02c717545ec8de10ef2372c259814c8263140c09840bd800201343438567017a265c11e813186a610f443040bd915a1bcc219404d804e08bc607804d17b237844ec89e716ae3be40c685a7161a244a026c001004e303c226822f0caa22cc4d689531e7a2c3416983050a82090c29e85470fb2206402689250d9e06943ad8130804f02f400089bb045e0e540138209078e00143bc89750d7605fc0b0c4b917e503de0bf810c817b1a0405e40d7800225e479f82e506fe2d0c6028897194e0a8426488291bfe0b5205ec001004e08bc06b89ad1352275c00089ad0d760f1c05e800512e1035e0008027045e035c4dd88ab129e07a41ca89d70ef61b24363805481af009c06b40ed800203b206bc22f01ae275c10486bb0e1206fa06bc001078e082411789531e7a03b406b8fd51afe19043ac837d08062d6c05e80d1117214bc0a781850c1610e206bc001045e03b41e386bb017b1c2425c84d70b2a23e408880ce80ab0a3c3424027804e015434089a880ab009c05e8055004e08bc00286811aee2f64455897513ae1e2418286bb0d8e0edc1df85950652151c11382f90976176419e80150f26041c2638162818b264c05bc4f90baa22b453280c501ee1d1202ac02700021a044dd4027800208bc01389ad135e015477b40b580c607941668c4906260f9417481bb0fe6035a02ac001135226b438486bb1296228c002897100b62f6435986b11df22b1c3c485a50b4e0edc3ea82f9011e079416682af18c6090c1898d0b0a5e044c60f4027800208bc01389c313ae00044e189551aee22dc6f38bd9066207a41ca81e718360c3431e808b080a159c4c54027845e009c4eb8001004e08bc45989bb12a63cf47ea86410eae1d642018b5b0e1235fc068816b016e03b46e286d7066221045d3844d00aa02d205bc001093a124c20485831312175464b8996816b00044dd86551cae07e429789890536207a013c22f016a1b1c364800517b2009c1a88329061220b440487ff072a1e2418283b7077e151c25d85d90f26130c05b89450f3a0be40dd810b1ace0a7c0a083370b1213e44a340b783d22bf4186823b0eb6162205ac001045e22cc4dd89531e7a03b41aa80b502c202da05ac065093e128424a863d16221d5c3148627032a161c40180b50b71058600089530d7609c440d8e4104160edc10682050e1219cc70182c2816f000418288b305120b441c98c1b15fa0c3431e80b702c205943ad82e705260f842c283eb077e17643f042d1800222cc3de4289800222cc147828883f319fc27981f8851f05b40b78312851313c42d7422f800225a44af8967045e1af4593877906fa05bc14782891ed90a3e000888f12ce169c6ea8b0d060a0ca414742b9964e1af43bc816f181e169c15682b786122c34182853c855b09fc16786410e72090c2298b64845f258c340800112d2257c4b382ad0eee1de47b682bf000205bc4b38f6d1baa258c44786550b4e0ca415b89590536256c11e855306a62fe43898015045e0f2475284e30585)) (q (ReplayFast.packedGroup 6 0x31bc5bf83bf03ba062c18688530eb637d429e41e9819a06fc170843f03cf154c5fc41e581a6076c4b441e3800a042a0efc10b04a605de00281fe819b06fc06680d312d200140bb897a819b06fc0668177878e08240bf86d10e1a135c0bb40cd837e339c318872b03be078c44780ff12ae256c7b68f710ef22dfc1de83e1094222d406683de83c7078c06a80cb017e00b409180d7032e0f0c5bf8897193e2b2c11c849683c729040028973007625b20efc3c7037e0824203837083b700144bd41d386ba22fc63a41cb8d1a1b440e583970601072e34686d10ec22e3c0ad41bf825e06f60de800303aa042c1308b3904e506f60df86550006042c12981ef0e5600140ff81bd04ae02dc0e141bd85f2140c2a98353037a2fe417e8337002a2c8c14f41bf800607bc13b810b03aa094c1308005037e095c0fb81ff038617544eb877b0b52005c10841c384120f1c0bf826309520e2a0dfc003036b042c129800508de07fa060c5530a062fe438680c1007a3c3c00a8b4909a628420d6cb1f04bd00060008fa48043000401041a58002207a0cdc0010385065e0008314832b0004731418d80021ea20c4c0011c310616000830a82fb000455f417580023d020b7c00106dd05ae0008a9682cb0004478416180022ea20acc00117d9055e0008fce82ab00047e8414180023c5a09ac00106d104c60008c82824f00047c240ad800202b2092c00105ad048e0008f3e822f000477d4113800222ca086c0010539042e000826681ff00044b340fb800224fa076c0011375035600089b481a700044e140cb8002262205fc001132d028600083b2811b00043784087800226b2037c00112a500b60008978802f1b2434940038002000c00b88a3135a257c4d3802d13523784037801b009a2f6419884470652202c77c89d70c26021c4c784f91bde022c3ae830d00560a9c6b382d3031a1262043c001002e26b44af806f000a1ab44b8406f8002005c4d6895f0006269c01689a9000a25c46f088a3135e3afc3c985d116ae2c344eb85a50d8602d410480630d0a055421c83790b8e0a3c0ab89e703ba0872016c12f0059018e10483c708b500b60008017005a263c4d689af0e56000c4d3895f114600ee56389d7094200143c48c9f16fe21242a3853d105e20c441988070d96018c04782810b5606ec492878c805b000400b89ad12be00144b88ac713ae128435d85a50aa6140c77c872b1146076c3ea828106262fe405080d10e1a3d2c29740278eba28bc070808a80470fb436a802c802f000c00b801b004a008c01d805d004e2f6403780871aee015c4eb881d0d8e0cc405f808d0d5a264a05fc39503d228e40f3830d0ace022c2028984804f00040018017004a008c01d805d0c4a006c4dd80bf004e17b4281855314ae15242118a991962104437b83b7035a1ab44128f0f12f23f3c0e2862b1855009e0008233137607ac02e86250036265c27c8c2b0eba35d44bc82e3079a032c61a88db178237a4587865f11e2061c2188135004d032e1e68f071bf502fe00089bb004a254c79e80ed1b6a0dbc106840300e60f3417c892101aa0cf414f812501fe14bc6f486050f59021e002805d00de25d201dc12f002d008e00089b5025e045a00bc0010006005c11980230076354402e811700de01644de406f8c4a35dc35e8b27040e29dc3bc8d9103c605bc11287ea8077008c00b8003007601740438969000a2b1c4bd85a5017e0824131817f08721c34206806f002902fe4eb86c7000a25ec1ca8625049208cc5ec8057066220740468999047a154c0f381e309fe1d7418380bf17f20bfc060c70d00dd023631284f91aea1d74045842f152a32c410b40878e5608cc02cc0af16ba189412480551c420f0445a82470119015631285db015e15cc0448399105a09343bd403b8046000c4db800312c2229c0028d7713ae2b1c4b986bb0d8e169401d82090d0a05fc0af870d09a100ee00189610e5602dc4c885531aee229c4eb86c717b2111c402805710da0cc41948395183600140f381e30f1213fc65383bf0eba2cfc174808b0bb21e4c0438141029a11e42c4403380660e3c71e403386ce18942ed8b5d0f8e1a2471b40238002000c4da86251386259c4598017046602bc2ed802313761ea45248a930f26066c091803a804700044b388b30e56008c0198997047a01541e3840704d2035a02ac0010c4a176c057896711660c142a0808909fe209c3ae80bd05d219f421580a1131100ce31285db015e2dfc01340238002189445982e703c6008c6e2830d143a18f40b5817c804f18940c4867c802f005c013800300ba35dc01989b712aa18940f48de714ee0e5456381e7061a0a3c2a985670eb61a144cc898b146609ea019c027002e000c6bb805d0066045c22780af16ba253c0f48ac7016a0152019c0031aee0174002803300b203044a281db072a329c2b940c18aa612ba02ccb5d0c4a176c057872b1aee03040f484af0ad6062c2b98059104624ca02cc625032e016413740c19aee251c5bf8ac70f8e14f429385c6806725341ac8ac6802f000401380031aa2223c4b48cfd12c2250c5ae8cc7015e00cc4ab801712b608f42a980a1016a0f1c09940b5899e38fc18440a18002154c17c8bf919b21c3400a85bf079209ac1b980df165a2fb40ba823108c23eb200bc95712d2176c4a18cc7111e) (ReplayFast.packedGroup 6 0x944b4800713ee1bcc45682bf11d9002e0038003004a08bc001802512d2001c4fb80431c2d001617c800a8007001400180070126011405f803b01a61c6c07c8cdb0ce602741978ae4807700ec15f88ad1c561bcc1db86fa808b001c022801301a50116237803b800e00640168141113a2d0a005c3cd0e36030a002c00b000e0e5400282f90ef21aec58e8b2d02b609b46eb8fbd007200ae0ac8460800b00ec0158003000e024c1ca80050ef225ec35d80c88077002c01d802b0016001c32a80190189010e4fb8b6d172e010a015c02b000a11bc003801312f500ae005802b00770e543bd85a91bc2083c6538b0d027d00ae00c88ab0f1e04342818003000e024c1ca877b0b4a00143c48975076e154c69682f9036605ec292400b84120afc1ca80190ef600143bc820f12ea1b0c36287610d0a0b8c13c4007800e00ac00c82730216002c01d811f13b2075201dc0070056042c0bb800a8063169c2d483090f4a0722015c0070016000c00d8019023e00c401580d501da00b405f837f05ca13e4187875d001a35f403c807703ba1944201841d0196065c5a08457146602cc0878400805700c4003800b0006047c01d813d000e002c1ca8003003601343bd85a9000a1de46f0820f12da003c19884f91bde022c5b0830d005603440ee80b301762d044b54031800e002c001811f0a0600c4016837f05ca0c3c06885530f6614aa018c00700160e54001877b0b4a1de404f85ed0aa61aec04c8de9006100ee003800b0006047c0cc4007800e07bc00c827303ee1bd4092810d0076095c00c8793115a174410483c7090e116c21c84a51506186201dc1b5000f001c4db8019137a22dc4b480d3072a1dec6f089d70d86003c002897b08de266401d82790b8e0a3c17482d3059608fa01dc969003226f445b80d3072a1dec6f089d70d86003c6f7800306621a1404584f916c20c3401580d103ba02cc05d8b411315003e022861302d20ca2003c019000e0354076818d000629243c981230ba20be423780bf0baa08241e3845b08720034254801506f2053c02d8bcb019e049c56d40078032001c4b1896114920ef44ab82f908de012c1048760800f001c00783950076378456389d7041e1284095899116b2058c310412b872a329c58686f5016a05e434282d30b8d00ee0018631003200ea007c007000618c400c8233072a2b1c4eb8ca7041e16942508789076e0efc007803b1bc204ac0bc89911b96151c59f881104f2338c0c54179816a1a1413c875905ce197c2ed88e482571bd426a8045127206e4194403b872a083c4d8803b1325003e00781be800f000c00c810d0a06154c09581cd000e05e442e807b099a0602095c5030aa6000c00c810d025605e442e807b099a074c0c0cd4d1af502a60b38d810205001e04f8327030202a448c8006839b000c00c8c590ba207340eb818d0f25073662c8b1709b20f3c555801f0399075e0018019013e16943c9877b072a326a0e9c01918b22c5c2e884d903060be414241cd8032086462641c98fde32ea0dfc15b15d506b61f686db06ea11f4255419f85c2101c20d8491096d066600c800512e9061e1e28e3682cf067c024818702ce06620c3cdcb0092061c0d6832909aa151c3ca8a5503ad06b62ef825c833f1b14167877904fe305a0c3c6c309ca1ddc24e8c708293101c00c83c7039a34b209fcc0f009a1f7209ec00512e500560bf84a90029035e52480ec803304bc00c40cd8e263a1200cc1bf00321a040e940bd8126230c58d87610a223132013c1f708de07bc12b8ce70359006600c81bf017a033404780270415023e10880d2804f18c4395808f136e22dc4cc898b072a13e4216877b0ef2169c2d48a331592175c06b85410a8e0224194886d0736009a06bccb107361f52047c72b011e02dc4c8408f8c621cac1ca8ac70ef2035c2d385a9195a358442484cf107a2134184803b09d20a04047813f12f9035e1ca8bd9158e275c10783051092133c2d38807027a0c2205ec0d7017a06fc2a985030da21c340c388f9023a21740a489fc830f1c3436b41578c06181416c413f833e0c4a07bc5910092084c68b8662817b079405e81870032079c0fa811301fe035409182e511422b2c07b8157078635840e4813f0fc107d60f38019037e18c439581f5111e07e20fac00503cd026604c85ef17f2041c1fe41e7817a0064066820701af140c0f340bd8032035c06980ff01aa00b41e18d61017a0c1428e40d79ade006406681f501ae082e4b4896112b22c7c4ad40d781ae082c108c0d5017e2c7c065420b800a081e4b9896d163e25aa0fcc3bd14a622d42d388bb1b8d07d60668019037e07ae2a985030a4a107c5818d2d06e217ac55584610da21c3435a85330b3d076e05f81231c55035e0ed80d2819b339c0df4019837e033406b81eb03f207d400c83c702fd07d60df84f303ea0ffc20d89ed055219d416e8b2083eb05fc04a86d103ea0aa20fcc1eb012600641e381f8803319d400c41f98e2619d4432867509da103421c8b29029e0a3403e41eb8cea0b8455983b503d605fc1ff87090da213420f5c675068e0caa06bc1e501ae223c07f89571eda0ef43bc88b51ee2206c0f4c4a10d09035e06686550e5607a40f580bf005a048c06b8b7f112e0b1c1d841eb83d203340df8f6d046a1de435d80051ee229044b6896b0f12))) (q (q (ReplayFast.packedGroup 6 0x7c402481c715f5022e031808d004a1ddc3bd86bb06fa022a007cd1b110e006c2d483090652371c1c2800f00ee030c05d853d146627ba061c931125624cc61f8b710dca1232056c003040236b406180ad0e31031e001896b125e25cc178896d085a03940fd80c30432251405ec6670c9d0296001802502a20004031808d003626c44ba893b130a027c1c28dc70b4a02ec35d80a5132610b451980f7129e08046d680c30e310296001855314ae140c0838525107212b40cd408d8006009420e8567011a195c297888910e102360018e471cad009601280010036018c34e85a90b4e169402e804f011a029468d8309026e031c00d80bd1842263c1c280bb146601dc29e40bd800e0642052c00305e201744b98971125e25ac6658625097a29dc37c8779049207741be83091ede0c8c29e894501a206dc2e0408d800e018c000801b135226c44ba808d0c4a0bac62081911325013e001856b01d2234c5b3852f022e0fe4210402580c61a742d2804b038a159c2268001003616a42d3805d009e02340528d1b065202f406180c7026e032411e8025131d0326427825514661f2c2738737193a279a063cc21126d030e001833f028902f62b385ed14ae140c0838cff1a5a381c06340a5800e01744b989711996189425e8a770492357c1af408d800e006c34e85a90b4e01743c789a9136225d4312824900ae0c24198819110da13fc4c9875d14660bb407085a2809f000c025801f05ee0d3402782b30fc60d0447e81d1011a2d4408c409f94a625d2045c00305e23c8407282191a650206438876080f3000c20e80e90ade33d4297815b10e2140417a4063825e0002030c0a5000500662168a330031017e001834105e20d3446980e903f606546ec815b0a5a105c70d401984aa03da000c01901aa034c09180d700be0064069802d01aa0004001872b0f9a01bc15880bf047a0c8407d8d61030e0f0c60285d1034a339c2a480cb0846164202fc01901a6048c016800100061cac06980d50f9a01bc1e18a7b001a02cc5a580bf0196065c5bf81510b2203ea00cc0030002006402f8061136e22dc4bd89bd070a294c02685a50b52371c68d807702a21aec1848941017614f4031808b14662662031c00302a208040408dad0ca21484010406180be006403088a712e61c444d8406180be0064000863100c20ef452488ab00f1018644989751492013422283bf0169017e00c800100be25ec00188b70e5618c43e6895514a6169c2d48dc702a2339c4a0898b00921f5416682810485017e00c800100be25cc67382b114a6264411e85a50aa62fe40f5405f80021cac00c86311ac20c14424850d10d2018c03c8dc700be0184365406380061b445a587cd0e56081c4a2896b0a060c844978049092e108c2a98bf9169220e40f5870d007a055c42e401980020064031897b137a294c6e38d1b016626644de86c30d7622dc4db84870d0a262c0af85c7085a027c3988bcc80c7000c0008019021a08240c185d1090e0f1c0a88063087212942ee861e81770eec164405b8f9a000a00cc0030e5600041048487078e2d9c00c805b136e262c4a08999085a1f344aa804917d6116407b84c1097e347a02dc00304120f1c5b38001090e006439587cd110e000431880bb12e604a44a68b811b8e016c07a81e88177221c05d8079877a01e205dc945125e25ac4b68b7f109201242168c9f092d02ce170809c8117000c281855310722154051808b0431028e001841f00f61b6c04f887100d9027e001883b0ca2080410c408b8006107404f808b064d02765808002811731a443f40018016000401680d3180a076c023c5d1000608241e3806306f20dd42de8e58800300044d789b70c4a09244bd8c2114a636440058999116e011c02b84f9146616a4436875d16760384184805985da168a023c00312f6371c35d8c21137a26dc31282491b2216944cc88b704121a145b384a902be22d40b681690b8e25041db811b022a0b1402380ef00b2262c2168049152a2554106833280b3000c5b3804b09e6159c0368eed1af6363439f8130800300044d38f4314923d0c451897100b6016455340799492294c02d80599b8e206c019c4a10fa9000600088a712e604a41c283e10ef2016c00b870b07bd000631280af04920174000803300b22dfc2b9805b877a22d202cc385077a329c3e74001800618942ed80af049201745ae800b12da00045bf80b50a8215cc104884107321dec2d2816d0b8e05a45b3892f0236170411c82370c7a3d140a9404b8006159c0d7403b875e137a00cc5530a0614c41e380191f9900ae00181fd03e6395c2284025964e1af42d280da8033101c5fc8f010871002e5838002800300044b9889312f625c43958058800f0c0c001c003001607bc00c8005000d006600181de8017000c012878f001600ec00c802b0575010e04a801480570be400382bf017a1d845968ae502b608141368e530c8a0d6c01586b68077000c003867b152200ec0ff82f9044e2db45cb833d01de095c60082be8077000c0f18252804b000c0da400b8f1e06f2001c0030016250c021803b12b60be4001802512d20afc022c0a30ec1010e001802512d200644b180ff10c623b47b68791187d00ee00c8003004a25a44b180ff111e00ec237871112ad00ee003824f0291002e0018025000e08bc005895b0006) (ReplayFast.packedGroup 6 0x20e4001409d800e036204dc83b0005025e5b78002812b3dd40014091852e000a044cdbd0005021600382ee810703ac001407f85e2000a03bc00703e101d6191800280e30bcc001406b873e000a034c3a10005018618b800280b3080c001405383f6000a027c33f0005011e1a08002807f000c0a8803e806b000c0008035012a2aba020c003078e08245b3403f807e0104001800101d215ac1a688d311fa0a446de8e57044214ba01fc00100060d344698291074200fa020c00300020bcc041401d8002000c179829704c600d420d8095003a00541ba8816807b101c06e40358006098c13689db1b7a1b5426e402d8a06051a015c17d131500a600182f101d2234c1a6856b02a2238408b8291032a0744741807d009e08240e084f3066a186c0308b90804b000c15e81010abe00f4281854a8043000c03f82f10106154c5fc883900560c7405082dd04a2087c11182fe802310340884001802200840168001000e006c3c781130caa01d401480cb002602fc27c812f01da01c4012803500de055461f82d316e60e0c1c083e309ca111c034880b10de1c1c04282ab18ee06ea01ac003003613e41138e9715160f540778e7f15090096003800300ea004c05f801b09f204bc07680710f1e19541db85391d2e00940aa4029800e000c03a878f0caa09d40378013025e03b40aa82d316e61bcc014806b07bd00a626083bb004b0ee428a4011800600a4010802501da010406580d3005a000432a803500de01e409182d31a6a29ec0c38089103a300c008402980060084069802d004a03b402080cb1a6a000432a8079181e061c044881d03b62d0c60286f30ba200a40238c5700de03ec1698c02808f000c19f822715160b047528053048a0412020c0790042034c000815d03b5009600080410042034c0128001008e02940ed4047804200b4018c0471809009601080d3024600040128e2b192e02fa012c23500010086012877906fa008401880010016000c0a882f10e361d8476380e503f608b417a81091ada147c6a5833c804b001c00080750043000c01880770eee16943bc837d004203a417a81be8043009403b8059000200c404b87770b4a00846e38090812f000c33d8b450402215420b80eb012d01de00180590062000435d8b9500f2054444380770eea0a0c04f81351f061c444a28b0d05a63604040c305027d01de001802500b200c400086bb172a054444380790caa1dec2d284a10b520084040809102761b14388833112aa262c40c804905a601dc623409785ee38ea048c025110e25ec4ba896b128a24bc0b3896c811b000c1048e4710fe1054296405980620004020c67500c60d7458282408063016402080010e3600c4012807b036219ac4228d9a80f7029c00140598082004c000404180620104048897a80830094018807900021a742d280210caa010404d871100b2025c4a24059800200c4012869d0b4a00840464041930a0a6c4c940218006140c2a980411a5a00842924031815a04bc03c802500f622dc4bd89af1316266452983851b8e13e43648b3b0062189c202842519e615f41f940318b52169c1848059006101ee097802500f202b403d872b0002195405d8a53030e16942d3804f0276221c05b898f128e0ef41c2809c817725ac14d896c815b009400080a58006140c384855306a620e45fc88b9025a110c79b8142813b29ec6ea87c4813729143fe409791260ae44b84091937a30844d7408d81ce000a03dc681000100960008093000e000401280130e3601d43bc806b86fa3b1c00182f10e3603944698ae7021210ec72a402580060004012869d0b4a01e4025822d0ace043432a815d00d61de41be88d3010201ec33586730876117c23185fb0a5d01ee00182f10de61e6439981a319d501ae000807902ba009434e85a5009608b432a86bb00f6221c0358081818a26f203dc00305e20d0419a8de5067101e6104809c80d7332c35e8711135d018e7ae800280c3026c04b8470807f000c72b82b300f90096000800f800613cc33f8567111a0bc433880cd045a012c0ad8091006e395c45c8e051641000601f800f01aa01ac0cb80cb004a03ec05f8001003613e403180ed168203c40798a3300f2073c030407981f602b403c866700dd018606a808700c219f2035c00f004a00fc05f800100c600b407d801b033a006c06a80ed146613e4035841d00f3000c178800d010101ae001856701aa044c043862516761d74176806100de19f419f807f0dc620e4036807706fa162a030c00301aa021c31282f102260b4c030853b02ca2a5465880ef0f96083429e833d076e0a1c6e8836d00d5018621786e305be1aa201fc001007e000c2f685530a06209404c8bf705fd00fe00780d50002000c2f6855b098a295c28188df169220e4211843500da01ec01f8327083a0244125887f065a0a2c284403f810e189432e803f1781009600780d50002006c01280bf09f201840658b4101de01e4045c151000501e600180d502d60bc41a087e880c3000c2ba800f01aa01e41a688d303ba045c0b7840307a500960318001004a000c2af85ed01d2295c65f8041169204741fa85c305ee03f42108083125a0864486402580c20002007c003000e018c04680250c62000400d82f102a20294026800b110e031c68d80ad011616a400783311272260c235894d1026)) (q (ReplayFast.packedGroup 6 0x4421d871d09d600ea004c001000e001403d829505a6075400486f31765002600483ed00e22774509826b008500360038005000207fc0f7807b052a0ef40d3400b8006003c00a800d000600040fb800b04be003c03f8ab9125201ec0298257052a017c10c842d017a08aa00ac00103de00640ff8001000e003c0fb846f04ae3f7c00a4019800e00040fb8f3b03dd005e61f80068017003c03f841d0ace1d84050800b0175003e0018005000e00040fb81d5024a1af4312863b03ba003c0ff88810035003e0028c21000d002e5d68e57010614ba003c003000209ca001c00b000e19d40318e5700322ca403e80030126230c29684170e8e08b401b86d10881002e097800103de001c32a872b0016095c05b80788017001c00780a4800f04bc0008017000e009c0054017800207fc0f78b43000207fc00581ef077a00ac37980070da2006402c82b501c631cc2a98b4b001602640f5852317ea01d2005c1c3000207bc0ff8b43000202cc12b800703ee1bcc368805b0d622d2c14a837504be023421684030082337c11540078002002c00f81f70002095c0f788ad000207540f780051baa1bfc38080070eee1dec1cc8016800f001400385a90b4e0ca4000802104ad005e0008005000e095c00b802196fe151a00fc1c3000207bc0ff83bd003e095c7158022803f000401281f700420a5400081d503de007c0c28007000a377c66385a90b4e1582012c021008e00940144021800207fc0f783bd00460084015ce2b04ad00860278020804700040ff803103dd007e1e38553005d001e0008276800b00040854003810627b404d4001800600040028006803b1c6c03880aa800f000c0038001025e00360068071079a0dac55c400d811201a405140038046000c006818d01a6001c00080c5017e22b400a400d806a000c0008007039601bc06a80d3007e03ec089800d018a2d2c05f81970baa1c5a001c0230005002604480710039000e0628003000e00fc0008009116e26dc4a08999137a005427c8a3304aa2bc471f804d0f5e0c2419483310a7a1f2c10a8def020616e40788b40803b280c1b9814f1919002600380c5000600fc000801d127226440048014803b000c0628007007e00044248887002a38fc00e84450101007601f893b0012264a00ac209035a0f1c04480148033140c2a9809f0059000e00180070da2016c3958631007e00045a58887038638fc06380191ac20c14424847f0fee007400f894712fa012407b809d00561e541ec87790ef6032c019402b8056212432d879118ee03d41ee80b50b4e1dea015c7930f2e196c1ed8c76803f00041aa88ad1c56300427c85d50de603c423b8764803b00fc4998b1f1261000e00386d1000202cc58e850f00ce007c00181731bad001e0118007010e00740158001018a00e400e807b034200fc028800700de0354076816516e2108c0cb84e10ace11ca01cc071165a01cc1e686f31782284c30286090d1d00ae06a80ed0002034c0c6810d14922a6c5498793076e08342e8802b017e065c2b385d5007e000410483c702fe181c294402b80e2037c19e401d80460074003812f01a6021c000835501aa189405785db060a151c23f882f005601bc00580bf09f217547158c010eba02e4042878d0eca0784249816e805704bc00e80d30002024472b802b017e023c2ea8f33009500ae0608000802b12a42418014800f001c011c00100e224a401f8ab904da08b428d814b040a01841ad401d800200740114007800200ac03d80070ef20df40c7801b80e20f341b5815b0159001e03d803f00ba00e4015801b018a001c49b894b134e26a44c789e715e2013412a8a331b02244c19882150426204c03b8db4800f01ec01580c5007e017401c800100361e3c028807106aa1af40b086c91362189402b886d13260f3427c8a33165a1d74070803d000e02e4058853b06d6108c7748343011100f668781e1190e1c1201cc12f005500be0d58132805700ac01f8097031201ec02e800b02ea09540048955135e26dc7cc89bd05a6331c577804d0f963604194400984aa13e40008355027230042ea8bd314ca0efc078814d00121d94417847b00ca169c1a4402b812e017401589af136e3e643128779054a1dda015c09700f600bc01f818902ea017401589b1129a269c35e8dcb02ce357a015c09700f600fc0c4802f02ea00045bf820900ba0f1c00a826b0532327c29e803916ba37540158a1b061100e664f894b13523afc1698445015100ae104803f031200040388b5d1baa113c342805502be06e445a816d076e17041b9802b00d601b2017c00100e20b840cf8407018601ac13287770b4a00e40f6803d005e08a204bc001001601ec011872b007e031c02e805100e2029c3bb877b0d760a0c1be83990192025c0908e56819300fc00c80cd0192127c24d8f1c814f0004005807b00461cac01f80c700ba01442d285a7019a159c27980a7012e09b436a88b9011205c40d487430c45033600c8849016a37544c78b1f1301032e13e8281182d006601f89551282266400c898a81930c142b940978ace13cc05388f90e1a1d041fd402380e2082401182630112025c47e80ac818f264405b89b6818b11bc00040c380e21aec0cf826500d600e2001c365000502ee4388002815b076400140a7835e000a050ce470005001e0038192813f) (q (ReplayFast.packedGroup 2 0x40058005001a001c004871b1d8e01fc0ff838500f60a540458ab902122e8c1db80168013002c009800c800f002400883cd000d00460058009003a001e0028001000e07fc61081d48013000c03d800903620034007c37b001500260008009001a01c40f78929008a095a004c00d0012000400583c905fa) (ReplayFast.packedGroup 0 0x58003000201c40038093001e2ae415180948003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471068 : (runProg 6 (evenMask 217) (s2471068,get4 s2471068 0) p2471068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471068 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,Z886,(R Z1687 u113 113),Z2434⟩,⟨⟨(R u7 Z286 7),Z3900,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),(R u117 Z1881 117),Z2680⟩,⟨⟨(R u91 Z510 91),Z3984,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R u57 Z2083 57),Z2824⟩,⟨⟨(R u70 Z677 70),Z4106,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1483 32),Z2283,Z3199⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z928,Z1742,(R u112 Z2486 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3922,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2696⟩,⟨⟨Z556,Z4010,Z556,Z556⟩,(R Z1319 u122 122),(R u106 Z2158 106),(R u117 Z2846 117)⟩,⟨⟨(R u71 Z717 71),Z4137,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R Z2327 u125 125),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1784,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2766⟩,⟨⟨(R Z601 u5 5),Z4031,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1404 91),Z2205,Z2891⟩,⟨⟨(R u112 Z778 112),Z4166,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1544 32),Z2365,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3769,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1035,Z1829,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u106 Z454 106),Z3966,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1213 u96 96),Z2011,(R u117 Z2788 117)⟩,⟨⟨(R u6 Z638 6),Z4057,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1453 u61 61) u157 157),Z2257,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨Z849,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R Z2404 u48 48),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,Z896,Z1705,(R u112 Z2467 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),(R u117 Z1892 117),Z2684⟩,⟨⟨Z522,Z3992,Z522,Z522⟩,Z1286,(R u121 (R u106 Z2100 106) 121),(R u117 Z2833 117)⟩,⟨⟨(R u7 Z688 7),Z4111,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R (R Z2302 u61 61) u173 173),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3545,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u91 Z935 91),Z1751,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3928,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R u117 Z2729 117)⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,(R u91 Z1351 91),(R (R u106 Z2166 106) u122 122),Z2857⟩,⟨⟨(R u71 Z726 71),Z4149,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2339,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,Z990,Z1795,Z2586⟩,⟨⟨(R u65 Z409 65),Z3946,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1170,(R u7 Z1978 7),Z2771⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,(R u91 Z1411 91),(R Z2217 u123 123),Z2900⟩,⟨(R u1 Z798 1),(R u91 Z1571 91),(R u112 Z2369 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3817,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u117 Z1043 117),Z1841,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u106 Z463 106),Z3972,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u57 Z1226 57),(R Z2035 u48 48),Z2793⟩,⟨⟨(R u6 Z648 6),Z4062,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,(R u112 (R u106 Z2261 106) 112),Z3097⟩,⟨Z860,(R u1 Z1644 1),(R u112 Z2412 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,Z1722,(R u112 Z2475 112)⟩,⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u6 Z1909 6),Z2688⟩,⟨⟨Z532,Z3998,Z532,Z532⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u121 Z2107 121),Z2837⟩,⟨⟨(R u7 Z697 7),Z4126,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1492 32),Z2311,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3559,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z947,Z1763,Z2541⟩,⟨⟨Z368,Z3934,Z368,Z368⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,(R u91 Z1365 91),Z2170,Z2875⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u96 96),(R u112 (R u106 Z2356 106) 112),(R u112 Z3293 112)⟩⟩,⟨⟨⟨Z188,Z3696,Z188,Z188⟩,Z999,Z1806,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z421,Z3952,Z421,Z421⟩,(R u32 Z1178 32),(R u71 Z1994 71),(R u117 Z2780 117)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1421,(R Z2222 u123 123),Z2908⟩,⟨(R u65 Z821 65),Z1576,Z2382,Z3324⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3854,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1849,(R Z2645 u123 123)⟩,⟨⟨Z478,Z3976,Z478,Z478⟩,(R u121 (R u91 Z1246 91) 121),(R u112 Z2051 112),Z2805⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u106 Z2265 106),(R (R Z3102 u122 122) u123 123)⟩,⟨Z870,(R u1 Z1653 1),(R u112 Z2416 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z922 u27 27),(R u106 Z1730 106),(R u112 Z2482 112)⟩,⟨⟨(R u71 Z312 71),Z3916,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u6 Z1920 6),Z2692⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4004,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1307,(R u106 Z2147 106),Z2841⟩,⟨⟨(R u7 Z704 7),Z4131,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1497 32),Z2320,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3612,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z963,Z1777,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z382 1),Z3938,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),Z1952,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u32 Z751 32),Z4162,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),(R u106 Z2360 106),Z3301⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3746,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2607⟩,⟨⟨(R Z446 u42 42),Z3960,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1193,(R u71 Z2002 71),(R u117 Z2784 117)⟩,⟨⟨(R Z627 u69 69),Z4051,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,(R u106 Z2253 106),(R u57 Z2927 57)⟩,⟨(R u65 Z835 65),(R u32 Z1590 32),Z2396,Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1863,Z2676⟩,⟨⟨(R Z500 u27 27),Z3980,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2076 57),Z2813⟩,⟨⟨(R u70 Z670 70),Z4088,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),Z2269,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z878,(R u65 Z1675 65),Z2421,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,Z889,Z1693,(R u112 Z2463 112)⟩,⟨⟨(R u7 Z287 7),Z3901,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u117 Z1884 117),Z2681⟩,⟨⟨(R u91 Z512 91),Z3987,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1269,(R u121 (R u106 Z2093 106) 121),(R Z2829 u53 53)⟩,⟨⟨(R u70 Z679 70),Z4107,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1484 32),(R (R Z2297 u61 61) u173 173),Z3200⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,(R u91 Z929 91),Z1746,(R u112 Z2487 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3925,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R Z1926 u166 166),Z2697⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,(R Z1320 u122 122),(R u106 Z2161 106),(R u117 Z2847 117)⟩,⟨⟨(R u71 Z720 71),Z4138,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,(R Z2328 u125 125),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1786,Z2579⟩,⟨⟨(R u65 Z402 65),Z3943,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R u7 Z1974 7),Z2767⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1405 91),Z2209,Z2896⟩,⟨⟨(R Z786 u96 96),Z4167,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1549,(R u112 (R u106 Z2366 106) 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3810,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u117 Z1037 117),Z1831,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u106 Z457 106),Z3967,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1216,Z2017,Z2790⟩,⟨⟨(R u6 Z642 6),Z4059,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,Z2258,Z3052⟩,⟨Z854,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R u112 Z2409 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,Z897,(R Z1715 u42 42),(R u112 Z2468 112)⟩,⟨⟨(R u71 Z301 71),Z3905,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),(R u117 Z1895 117),Z2685⟩,⟨⟨Z527,Z3995,Z527,Z527⟩,(R (R Z1290 u28 28) u154 154),(R u121 Z2102 121),(R u117 Z2834 117)⟩,⟨⟨(R u7 Z691 7),Z4112,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2304,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3546,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z937,Z1752,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3931,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R u117 Z2730 117)⟩,⟨⟨Z567,Z4015,Z567,Z567⟩,(R u91 Z1353 91),(R (R u106 Z2167 106) u122 122),Z2859⟩,⟨⟨(R u71 Z727 71),Z4150,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,(R (R Z2351 u42 42) u48 48),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z162,Z3670,Z162,Z162⟩,Z992,Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3947,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1172 32),(R u71 Z1988 71),(R Z2776 u53 53)⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,Z1415,(R Z2219 u123 123),Z2902⟩,⟨(R u1 Z800 1),(R u91 Z1572 91),(R u112 Z2371 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3823,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u117 Z1045 117),Z1846,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u106 Z466 106),Z3973,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u57 Z1234 57),(R u112 Z2042 112),Z2794⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R u112 (R u106 Z2262 106) 112),(R (R Z3099 u122 122) u123 123)⟩,⟨Z863,(R u1 Z1647 1),(R u112 Z2413 112),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,(R u106 Z1724 106),(R u112 Z2477 112)⟩,⟨⟨(R u71 Z309 71),Z3911,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2689⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z2838⟩,⟨⟨(R u7 Z700 7),Z4128,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1493 32),Z2313,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3560,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z951,Z1769,Z2548⟩,⟨⟨(R u1 Z370 1),Z3935,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,(R u91 Z1369 91),Z2185,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z735,Z4155,Z735,Z735⟩,(R Z1531 u96 96),(R u112 Z2357 112),Z3295⟩⟩,⟨⟨⟨Z189,Z3742,Z189,Z189⟩,Z1000,Z1812,(R Z2593 u122 122)⟩,⟨⟨Z424,Z3955,Z424,Z424⟩,(R u32 Z1181 32),(R u71 Z1997 71),(R u117 Z2781 117)⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,(R Z1427 u96 96),(R u112 (R u106 Z2250 106) 112),Z2909⟩,⟨(R u65 Z824 65),(R u91 Z1578 91),Z2393,Z3325⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3866,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),Z1850,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z481,Z3977,Z481,Z481⟩,(R u121 Z1249 121),(R u112 Z2054 112),Z2806⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),(R u112 Z2266 112),Z3158⟩,⟨Z873,(R Z1661 u161 161),(R u112 Z2418 112),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z924 u27 27),Z1731,(R u112 Z2483 112)⟩,⟨⟨(R u71 Z313 71),Z3919,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u6 Z1921 6),Z2693⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4007,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1312,(R u106 Z2148 106),(R u117 Z2843 117)⟩,⟨⟨(R u7 Z706 7),Z4133,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R Z2323 u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z972 u28 28) u148 148),Z1778,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z383 1),Z3939,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),Z1958,Z2753⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2886⟩,⟨⟨(R Z761 u48 48),Z4163,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1537 32),(R u106 Z2361 106),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3749,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1027 u5 5) u53 53),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨Z450,Z3961,Z450,Z450⟩,Z1196,(R u71 Z2003 71),(R u117 Z2785 117)⟩,⟨⟨(R Z628 u69 69),Z4053,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u61 61) u157 157),(R u112 Z2254 112),(R u57 Z2928 57)⟩,⟨(R Z840 u113 113),(R u32 Z1595 32),Z2398,Z3372⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3897,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R (R Z1875 u5 5) u53 53),Z2677⟩,⟨⟨(R u91 Z503 91),Z3981,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2078 57),Z2814⟩,⟨⟨(R u70 Z673 70),Z4089,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),Z2276,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z880,(R u65 Z1679 65),Z2422,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,Z892,Z1696,(R u112 Z2464 112)⟩,⟨⟨(R u7 Z295 7),Z3902,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u117 Z1886 117),Z2682⟩,⟨⟨(R u91 Z516 91),Z3988,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1274,(R u121 (R u106 Z2096 106) 121),(R Z2830 u53 53)⟩,⟨⟨Z682,Z4109,Z682,Z682⟩,(R u32 Z1485 32),(R (R Z2299 u61 61) u173 173),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z931,Z1748,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3926,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z2698⟩,⟨⟨Z563,Z4012,Z563,Z563⟩,(R Z1321 u122 122),(R (R u106 Z2164 106) u122 122),Z2849⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,Z1789,Z2580⟩,⟨⟨(R u65 Z405 65),Z3944,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u7 Z1976 7),Z2768⟩,⟨⟨Z607,Z4034,Z607,Z607⟩,(R u91 Z1409 91),Z2211,Z2897⟩,⟨Z792,Z1550,(R u112 (R u106 Z2367 106) 112),Z3318⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3811,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u117 Z1039 117),Z1837,Z2630⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,(R u57 Z1223 57),Z2023,Z2791⟩,⟨⟨(R u6 Z644 6),Z4060,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2259,Z3095⟩,⟨Z856,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u112 Z2410 112),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3475,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,(R Z1718 u42 42),(R u112 Z2469 112)⟩,⟨⟨(R u71 Z302 71),Z3906,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R Z1900 u69 69),Z2686⟩,⟨⟨Z528,Z3996,Z528,Z528⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u121 Z2104 121),(R u117 Z2835 117)⟩,⟨⟨(R u7 Z694 7),Z4123,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2307,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u91 Z939 91),Z1754,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3932,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R u117 Z2736 117)⟩,⟨⟨Z572,Z4016,Z572,Z572⟩,(R u91 Z1356 91),(R (R u106 Z2168 106) u122 122),Z2863⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u96 96),(R (R Z2352 u42 42) u48 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,Z995,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z412 65),Z3948,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1174 32),(R u71 Z1991 71),(R Z2777 u53 53)⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,Z1416,(R Z2220 u123 123),Z2906⟩,⟨(R u1 Z802 1),(R u91 Z1573 91),(R u106 Z2372 106),Z3322⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3824,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u117 Z1048 117),Z1847,(R Z2643 u113 113)⟩,⟨⟨Z468,Z3974,Z468,Z468⟩,(R u57 Z1235 57),(R u112 Z2045 112),Z2796⟩,⟨⟨(R u6 Z651 6),Z4080,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,(R u106 Z2263 106),(R (R Z3100 u122 122) u123 123)⟩,⟨Z866,(R u1 Z1649 1),(R u112 Z2414 112),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,Z911,Z1725,(R u112 Z2478 112)⟩,⟨⟨(R u71 Z310 71),Z3912,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R u6 Z1915 6),Z2690⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4002,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1301,(R u106 Z2144 106),Z2839⟩,⟨⟨(R u7 Z701 7),Z4129,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1494 32),Z2315,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3606,Z88,Z88⟩,Z952,Z1774,Z2551⟩,⟨⟨(R u1 Z373 1),Z3936,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z578,Z4023,Z578,Z578⟩,(R (R u91 Z1370 91) u123 123),Z2188,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,(R Z1533 u96 96),(R u112 Z2358 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨Z190,Z3743,Z190,Z190⟩,Z1001,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2594⟩,⟨⟨Z433,Z3956,Z433,Z433⟩,Z1186,(R u71 Z1999 71),(R u117 Z2782 117)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,Z1428,(R u106 Z2251 106),Z2910⟩,⟨(R u65 Z826 65),(R u91 Z1579 91),Z2394,Z3328⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3868,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1851,Z2674⟩,⟨⟨Z487,Z3978,Z487,Z487⟩,(R u121 Z1251 121),Z2060,Z2811⟩,⟨⟨(R u70 Z667 70),Z4086,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),(R u112 Z2267 112),Z3178⟩,⟨Z875,(R u65 Z1670 65),Z2419,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u106 Z1733 106),(R u112 Z2484 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3920,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2694⟩,⟨⟨Z554,Z4008,Z554,Z554⟩,(R Z1317 u122 122),(R u106 Z2150 106),(R u117 Z2844 117)⟩,⟨⟨(R Z709 u143 143),Z4134,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1500,(R Z2325 u125 125),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1780,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z386 1),Z3940,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2764⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2888⟩,⟨⟨(R u112 Z769 112),Z4164,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1538 32),(R u106 Z2362 106),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3756,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1031,Z1826,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u106 Z451 106),Z3962,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1202,(R u71 Z2004 71),(R u117 Z2786 117)⟩,⟨⟨(R Z632 u69 69),Z4054,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1451 u61 61) u157 157),(R u112 Z2255 112),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z845,(R u32 Z1601 32),Z2399,Z3373⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R (R Z1878 u5 5) u53 53),Z2678⟩,⟨⟨Z504,Z3982,Z504,Z504⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2080 57),Z2815⟩,⟨⟨(R u70 Z674 70),Z4103,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2278,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z882,(R u65 Z1681 65),Z2425,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,Z1699,(R u112 Z2466 112)⟩,⟨⟨(R u7 Z296 7),Z3903,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u117 Z1890 117),Z2683⟩,⟨⟨(R u91 Z519 91),Z3991,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1277,(R u121 (R u106 Z2098 106) 121),(R Z2832 u53 53)⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,Z1486,(R (R Z2301 u61 61) u173 173),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u91 Z933 91),Z1749,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3927,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z2699⟩,⟨⟨Z564,Z4013,Z564,Z564⟩,(R u91 Z1350 91),(R u106 Z2165 106),Z2850⟩,⟨⟨(R u71 Z723 71),Z4147,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2337,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z987,Z1794,Z2583⟩,⟨⟨(R u65 Z408 65),Z3945,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1168 32),(R u7 Z1977 7),Z2770⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,(R u91 Z1410 91),Z2214,Z2899⟩,⟨(R u1 Z795 1),(R Z1560 u27 27),(R u112 (R u106 Z2368 106) 112),Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3816,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1839,Z2639⟩,⟨⟨(R u106 Z460 106),Z3971,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 Z1225 57),(R Z2033 u48 48),Z2792⟩,⟨⟨(R u6 Z647 6),Z4061,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,(R u112 (R u106 Z2260 106) 112),Z3096⟩,⟨Z858,Z1640,(R u112 Z2411 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R u106 Z1721 106),(R u112 Z2471 112)⟩,⟨⟨(R u71 Z303 71),Z3907,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),Z1905,Z2687⟩,⟨⟨Z529,Z3997,Z529,Z529⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u117 Z2836 117)⟩,⟨⟨(R u7 Z695 7),Z4125,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2309,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3553,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u91 Z942 91),Z1760,(R Z2511 u53 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3933,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1946 70),(R u117 Z2742 117)⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,(R u91 Z1359 91),(R (R u106 Z2169 106) u122 122),Z2869⟩,⟨⟨(R u71 Z730 71),Z4152,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u96 96),(R (R Z2355 u42 42) u48 48),Z3292⟩⟩,⟨⟨⟨Z187,Z3690,Z187,Z187⟩,Z998,Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z417,Z3951,Z417,Z417⟩,Z1176,(R u71 Z1993 71),(R Z2778 u53 53)⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,Z1417,(R Z2221 u123 123),Z2907⟩,⟨(R u1 Z806 1),Z1575,(R u106 Z2374 106),Z3323⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3825,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1848,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,(R Z1237 u27 27),(R u112 Z2048 112),Z2797⟩,⟨⟨(R u6 Z653 6),Z4081,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,(R u106 Z2264 106),(R (R Z3101 u122 122) u123 123)⟩,⟨Z868,(R u1 Z1650 1),(R u112 Z2415 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z919 u27 27),(R u106 Z1727 106),(R u112 Z2480 112)⟩,⟨⟨(R u71 Z311 71),Z3915,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u6 Z1918 6),Z2691⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4003,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,Z1306,(R u106 Z2145 106),Z2840⟩,⟨⟨(R u7 Z703 7),Z4130,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1496 32),Z2317,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z957,Z1775,Z2560⟩,⟨⟨(R u1 Z376 1),Z3937,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,(R (R u91 Z1371 91) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u32 Z745 32),Z4157,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1534,(R u112 Z2359 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3745,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1002,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2606⟩,⟨⟨(R Z443 u42 42),Z3959,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1190,(R u71 Z2000 71),(R u117 Z2783 117)⟩,⟨⟨Z625,Z4049,Z625,Z625⟩,Z1431,(R u106 Z2252 106),(R u57 Z2926 57)⟩,⟨(R u65 Z830 65),(R Z1584 u96 96),Z2395,Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3895,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1852,Z2675⟩,⟨⟨(R Z495 u27 27),Z3979,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 Z1252 121),Z2064,Z2812⟩,⟨⟨(R u70 Z668 70),Z4087,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),(R u112 Z2268 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z876,(R u65 Z1673 65),Z2420,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z926 91),(R u106 Z1736 106),(R u112 Z2485 112)⟩,⟨⟨Z315,Z3921,Z315,Z315⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2695⟩,⟨⟨Z555,Z4009,Z555,Z555⟩,(R Z1318 u122 122),(R u106 Z2152 106),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z714 71),Z4136,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R Z2326 u125 125),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),Z1783,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3941,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2765⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R u91 Z1403 91),Z2200,Z2890⟩,⟨⟨(R u112 Z772 112),Z4165,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1543 32),Z2363,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3757,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u117 Z1034 117),Z1828,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,(R Z1210 u96 96),Z2005,(R u117 Z2787 117)⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,(R (R Z1452 u61 61) u157 157),(R u112 Z2256 112),(R u121 Z2944 121)⟩,⟨Z847,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2401,Z3375⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3899,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),Z1879,Z2679⟩,⟨⟨(R u91 Z506 91),Z3983,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1260 121),(R u57 Z2081 57),Z2823⟩,⟨⟨(R u70 Z676 70),Z4104,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1482 32),Z2280,Z3198⟩,⟨Z884,(R u65 Z1684 65),Z2427,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471068 ok2471068)
