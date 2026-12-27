import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 116560715481146) (lf 31339370061833) (lf 31339370061833)) (lf 125358554259650) (lf 8302034753247350751392)) (node (node (lf 954862087250813074) (lf 3178801) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 5436465223) (lf 8121032805)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 188022797295686) (lf 69826572574767)) (node (node (lf 6644097059) (lf 3506557) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 139103053766861) (lf 140754200232120))) (node (node (node (lf 147339658756124) (lf 3260685) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447385737) (lf 1966192) (lf 128104447385737) (lf 128104447385737)) (lf 117661570228418) (lf 55531981545509)) (node (node (lf 100615985488019) (lf 3309881) (lf 100615985488019) (lf 100615985488019)) (lf 62125695688745) (lf 16040714443) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3162467) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 136903762043033) (lf 16040911023)) (node (node (lf 10773348923201055662114) (lf 119856968712216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 53332690034767) (lf 1711436585126035516))) (node (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 1486237360290627659) (lf 61029942616163)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 123159329751244) (lf 68727060930661)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 1116994424628641944) (lf 12765696389844702937114) (lf 141303419363565)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 1720444884831944766))) (node (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 138553498501216) (lf 12684992683) (lf 12684992683)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 186923151433796) (lf 15906676909)) (node (node (lf 1297089471455674396) (lf 3539315) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 105015911211163) (lf 51133398294557) (lf 1007715)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 9371954918371161194654) (lf 141304358969569)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 125356808634426) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5302181955) (lf 9445746396616225063072)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (lf 11879702699) (lf 6375989323) (lf 66528037642281)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 14967054551) (lf 13503584176538181550126)) (node (node (lf 11476967587) (lf 3408255) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 123709890928797) (lf 8389615707))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7047012421) (lf 13134550210374361710628)) (node (node (lf 963857191877664914) (lf 3506491) (lf 963857191877664914) (lf 963857191877664914)) (lf 1369155862660481064) (lf 8781650092566125297862) (lf 1117024664621465768)) (node (node (lf 14832607389) (lf 3342691) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 136904298930329) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 131951596797976) (lf 99517413499043) (lf 99517413499043)) (lf 11732412989545260630046) (lf 69825498701911) (lf 139104127525053))) (node (node (node (lf 10109040946669330530323) (lf 3408153) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698520779) (lf 56631493189671)) (node (node (lf 101715631349909) (lf 3375433) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 1761493) (lf 68727060930605)) (node (node (lf 14966595743) (lf 3309935) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 121510733373595) (lf 141303419363505)) (node (node (lf 56628540137507) (lf 138549740404776) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 123710025162959) (lf 141304358887615))) (node (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 13758980293) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 103366241058964) (lf 1531274456545656852) (lf 132507057823949)) (node (node (lf 123705863938201) (lf 3424633) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 68725987057749) (lf 2039929)) (node (node (lf 1035923583082487970) (lf 1490998) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 55530505150531) (lf 53332690051153) (lf 141304224686305)))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (lf 6912860231) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3522869) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 7449862223) (lf 136904835916005)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 14967038151) (lf 16175194287)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 139103053717661) (lf 8255135803))) (node (node (node (lf 148439304618014) (lf 3326223) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 1477237857751449668) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (lf 97318457409704) (lf 62128917192783) (lf 15906463915)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 1117015867454570648) (lf 62129856946257)) (node (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 52232909938767) (lf 1153060608667254972))) (node (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 7969822186296669536392) (lf 3490121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782372) (lf 1794263) (lf 13429788193594314162220)) (node (node (lf 12819095703) (lf 3441009) (lf 12819095703) (lf 12819095703)) (lf 94902964506261946789871642) (lf 999920078253801626) (lf 141303419347121)) (node (node (lf 10847144912193109418018) (lf 1474612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6644392003) (lf 140202833862815) (lf 140754603065534))) (node (node (node (lf 99516071190675) (lf 3424553) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771277) (lf 7584161895)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680279) (lf 14832803989) (lf 139104127590605)) (node (node (lf 123156108116120) (lf 3539321) (lf 123156108116120) (lf 123156108116120)) (lf 33539064504349) (lf 68725718556749) (lf 206716307046456)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 6778691653) (lf 1585320401457348640) (lf 1157564759124345056)))) (node (node (node (node (lf 1376393) (lf 3211529) (lf 1376393) (lf 1376393)) (node (lf 128104447402121) (lf 1785946) (lf 128104447402121) (lf 128104447402121)) (lf 12027736550504854511682) (lf 57731139264581)) (node (node (lf 100615582834835) (lf 3473719) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 14966989007) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 999917878962077846) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 9298167940976811278492) (lf 1711436586065690684))) (node (node (node (lf 13825851550) (lf 3195157) (lf 13825851550) (lf 13825851550)) (node (lf 11745468587) (lf 139652204838996) (lf 11745468587) (lf 11745468587)) (lf 1663051) (lf 127558718357668)) (node (node (lf 10330428900450345598996) (lf 3309887) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3557187619) (lf 7584096337) (lf 130857723052202)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 12765570287955624935450) (lf 13577312605488510795824)) (node (node (lf 1026915284316102818) (lf 116559507521576) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551833759) (lf 69825364451359) (lf 69827243663455))) (node (node (node (lf 29138736029715) (lf 3490077) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 125359358771296) (lf 7315234853) (lf 7315234853)) (lf 7315497035) (lf 130857454854342)) (node (node (lf 32437539397651) (lf 3260747) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608667668) (lf 1794195) (lf 16175177933)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 8892402629997261095088)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 1614019) (lf 140202699579599) (lf 141304359002361))) (node (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 15906611405) (lf 7047274537)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 3422855203) (lf 3391869) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 123709890977997) (lf 141303956054201)) (node (node (lf 31338833174537) (lf 136351656640566) (lf 31338833174537) (lf 31338833174537)) (lf 125908377182403) (lf 123710025179345) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 57728186064937) (lf 117660227125306) (lf 57728186064937) (lf 57728186064937)) (lf 1026937276964839618) (lf 9445746397716005191840)) (node (node (lf 954862087519248530) (lf 3211569) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243495) (lf 6376005711) (lf 66527500738601)) (node (node (lf 1946378261) (lf 3539291) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 188022797295638) (lf 69826438291535)) (node (node (lf 3422904355) (lf 3539325) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 139103053766813) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 2031736) (lf 128105521225897) (lf 128105521225897)) (lf 126457663250626) (lf 59930162274341)) (node (node (lf 118209782145171) (lf 3359035) (lf 118209782145171) (lf 118209782145171)) (lf 62125695672361) (lf 14966972615) (lf 1117024664621465828)) (node (node (lf 14832378013) (lf 3195235) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 136904298930389) (lf 17114718415)) (node (node (lf 95119098552483) (lf 123155503644696) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 69825498701915) (lf 141304224653533))) (node (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 11745452195) (lf 131955757547606) (lf 11745452195) (lf 11745452195)) (lf 120410416455883) (lf 61029942616135)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 131955422773452) (lf 62129722662989)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 122610379350219) (lf 132507192107217)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 1144019320927797406) (lf 123710025195727) (lf 1720444884026638398))) (node (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 186923151433748) (lf 16980484301)) (node (node (lf 88521357631641) (lf 3252619) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637226) (lf 68725718605901) (lf 1007667)) (node (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 5704818755) (lf 9371954918370892693662) (lf 141304358904033)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 126456320278586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5839052867) (lf 6913040483)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 7449731147) (lf 7584161833)) (node (node (lf 4093911069) (lf 3162463) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 14564384967) (lf 16175194343)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 139103322218701) (lf 8389615675))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294601) (lf 13134568226422339960868)) (node (node (lf 963870386017198226) (lf 3522875) (lf 963870386017198226) (lf 963870386017198226)) (lf 132503030849709) (lf 1712209) (lf 1117024664621449384)) (node (node (lf 8117414157133615939732) (lf 3375461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 1117015867454570708) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 136349643374616) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070564040734) (lf 53332690001951) (lf 140754468831452))) (node (node (node (lf 10134659219) (lf 3424537) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (lf 13893198019) (lf 13208364209916567371846)) (node (node (lf 119309428007061) (lf 3408201) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 1794261) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 14967070923) (lf 141303419347177)) (node (node (lf 56628540203047) (lf 139649252048936) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 140202833862871) (lf 141304358756543))) (node (node (node (lf 10182836931263069331474) (lf 3309863) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 7047274597)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14564368581) (lf 132507057823917)) (node (node (lf 88521290514584) (lf 3449251) (lf 88521290514584) (lf 88521290514584)) (lf 104466155389082) (lf 53332555767837) (lf 25233924200)) (node (node (lf 1035927981128999074) (lf 116560447045686) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 55531042021443) (lf 53332690051105) (lf 141303956250849)))) (node (node (node (node (lf 2751668233) (lf 3547567) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402149) (lf 139650460008506) (lf 128104447402149) (lf 128104447402149)) (lf 6912925767) (lf 6913024035)) (node (node (lf 10256632915856673923090) (lf 3359031) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 100949364644900102929465414) (lf 128108608659625)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 14967038103) (lf 140203907735783)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 9298167940976811344076) (lf 2072701))) (node (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 131955623329876) (lf 32438747504683) (lf 32438747504683)) (lf 1477237857080344584) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3162431) (lf 13745439023113) (lf 13745439023113)) (lf 131953275027628) (lf 6510223437) (lf 16040681643)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 1794139) (lf 62129856946225)) (node (node (lf 125906229469349) (lf 100066832859176) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 69825364451415) (lf 139104060407996))) (node (node (node (lf 1237139) (lf 3195163) (lf 1237139) (lf 1237139)) (node (lf 4094042157) (lf 136354072559706) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 131407277777095)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 1761475) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665770) (lf 1810525) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 116560312827956) (lf 96218610196643) (lf 96218610196643)) (lf 11880144576919061954627) (lf 140202699612375) (lf 140754602934462))) (node (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 14295802005) (lf 139104127590573)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 68725718556701) (lf 206716307046456)) (node (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 12986944728738600452128) (lf 1157564758855909600)))) (node (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 1835104) (lf 101716705222821) (lf 101716705222821)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 100615985504407) (lf 3506487) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 16040730831) (lf 136905372803301)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 136903762043093) (lf 140203907735727)) (node (node (lf 55528894308389) (lf 1245208) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 9298154428528259072156) (lf 1711436586065559612))) (node (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 50032947060803) (lf 129757741613220)) (node (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187603) (lf 12396716473473078771788) (lf 15839346858)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 12765696389844770185242) (lf 13577312605488242360368)) (node (node (lf 1026919682631049378) (lf 117659019165736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 860289795624386718) (lf 69825364418639) (lf 69826438225983))) (node (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 126458870415456) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447589) (lf 981902380739608722) (lf 16175177901)) (node (node (lf 53328528793625) (lf 3424627) (lf 53328528793625) (lf 53328528793625)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 9445818464107209818288)) (node (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 140202699579551) (lf 141304359002353))) (node (node (node (lf 117110136316053) (lf 3244331) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 981886983818403986) (lf 3359067) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579666835849238) (lf 990910679573102740) (lf 62129856897103)) (node (node (lf 6644080675) (lf 3416479) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 139103322218715) (lf 136904835801273)) (node (node (lf 31339370061861) (lf 138550679928886) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 123710025179297) (lf 3195139))))) (node (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582308) (lf 119859250413626) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125358554316997) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 7449747535) (lf 7047258153)) (node (node (lf 4093878299) (lf 3195229) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 188022327394326) (lf 69826438291503)) (node (node (lf 6644129827) (lf 3359103) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 123709890928845) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 2064508) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 126458200121538) (lf 13134568226422340206660)) (node (node (lf 118209782210711) (lf 3391803) (lf 118209782210711) (lf 118209782210711)) (lf 1369121227842879528) (lf 16040714439) (lf 1080992019110461608)) (node (node (lf 12684861589) (lf 3228003) (lf 12684861589) (lf 12684861589)) (lf 11511025036863824265240) (lf 123709622493337) (lf 17114718383)) (node (node (lf 99517145063587) (lf 125354526933016) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 53332690034719) (lf 141304224653501))) (node (node (node (lf 3422740499) (lf 3277079) (lf 3422740499) (lf 3422740499)) (node (lf 12550791339) (lf 136353804124246) (lf 12550791339) (lf 12550791339)) (lf 13893214411) (lf 61029808365639)) (node (node (lf 101715631349911) (lf 3211591) (lf 101715631349911) (lf 101715631349911)) (lf 3959840787) (lf 131956429430990) (lf 62129722662957)) (node (node (lf 10805829783) (lf 3162479) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 14832853195) (lf 141303419363561)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 140202833862875) (lf 14093884496544365527102))) (node (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 7315628109) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 186922681532436) (lf 16980484269)) (node (node (lf 123705863954589) (lf 3375481) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637210) (lf 68725718605853) (lf 811059)) (node (node (lf 127005875364007) (lf 139650057355316) (lf 127005875364007) (lf 127005875364007)) (lf 6778560579) (lf 9371950412022486253726) (lf 141304224751857)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 131953878499386) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6912794691) (lf 6778806339)) (node (node (lf 47830836371475) (lf 3473717) (lf 47830836371475) (lf 47830836371475)) (lf 12819243183) (lf 6375989319) (lf 8121032745)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 14564384919) (lf 17114734831)) (node (node (lf 93469629776035) (lf 3473791) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 139103322218653) (lf 8523833435))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 123159530176596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436399625) (lf 130307766132933)) (node (node (lf 963870386419851410) (lf 3178813) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030849705) (lf 6510223439) (lf 16040960203)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 1008925627905638552) (lf 1974385)) (node (node (lf 125906229436579) (lf 138548666662936) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 69825498701903) (lf 140754468831420))) (node (node (node (lf 10403094675) (lf 3490073) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (lf 14698537163) (lf 13208364209916567371814)) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 1745091) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3375473) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 14967070875) (lf 132507057856721)) (node (node (lf 10846928735012546469922) (lf 100067638165556) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 5033746499) (lf 123710025162911) (lf 140203773386943))) (node (node (node (lf 10182981046451145187346) (lf 3375401) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 57731273498665)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 14564368533) (lf 139104396091597)) (node (node (lf 123156108132508) (lf 3473785) (lf 123156108132508) (lf 123156108132508)) (lf 1548349) (lf 68725987057741) (lf 206716307046456)) (node (node (lf 1035927981531660455) (lf 117659958689846) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5704884293) (lf 53332555735073) (lf 1157564759124410608)))) (node (node (node (node (lf 145138219417609) (lf 3383707) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716705222823) (lf 1736788) (lf 101716705222823) (lf 101716705222823)) (lf 56630687883331) (lf 13060754226330580041762)) (node (node (lf 10256777031044749778962) (lf 3408183) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040452267) (lf 14027448523) (lf 136905372803303)) (node (node (lf 85837127663781805736280084) (lf 3375457) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136309) (lf 14430036119) (lf 132507192058063)) (node (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3522835) (lf 1695903) (lf 1695903)) (node (lf 32438747488291) (lf 136353669906516) (lf 32438747488291) (lf 32438747488291)) (lf 1477237857751449608) (lf 129757943210180)) (node (node (lf 31337759301653) (lf 3211583) (lf 31337759301653) (lf 31337759301653)) (lf 3691421747) (lf 7583965261) (lf 15973843146)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 52233044189211) (lf 13577312605488510992464)) (node (node (lf 125906229502117) (lf 102265856147496) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 52232909938719) (lf 1153060608667254972))) (node (node (node (lf 1269907) (lf 3244315) (lf 1269907) (lf 1269907)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 1761427) (lf 16175177957)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 9445818464107210014928)) (node (node (lf 100616656707747) (lf 117659824472116) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 117110136283283) (lf 3522857) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 14832738501) (lf 8121032807)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 121510599237829) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 105180088500219139439820828) (lf 141303956185305)) (node (node (lf 31338833174565) (lf 126456051843126) (lf 31338833174565) (lf 31338833174565)) (lf 11953940565911115702338) (lf 1585320401457250336) (lf 1157563659344281824)))) (node (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 1867876) (lf 128104984289445) (lf 128104984289445)) (lf 127008023044291) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3522871) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 13893198023) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 136904298930391) (lf 17114718439)) (node (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 1826911) (lf 14020088513050138345532))) (node (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 123159664394326) (lf 11611234467) (lf 11611234467)) (lf 50033081278531) (lf 1062977070777794724)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959873587) (lf 132506252353743) (lf 15973564586)) (node (node (lf 4228112407) (lf 3506535) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 104576584825608357357895706) (lf 13577312604388730732592)) (node (node (lf 1026919682631073957) (lf 119858042454056) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196298414) (lf 69825364418591) (lf 1720444884832075870))) (node (node (node (lf 29139004465171) (lf 3211553) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 32437673615379) (lf 3457359) (lf 32437673615379) (lf 32437673615379)) (lf 103916265447573) (lf 1744981) (lf 16980484325)) (node (node (lf 53328528777241) (lf 3473779) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 51133398294605) (lf 9445818464106941382832)) (node (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 1630403) (lf 9371954918371161194702) (lf 141304359002337))) (node (node (node (lf 117110136348821) (lf 3260715) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 7584161893)) (node (node (lf 981886983952621714) (lf 3391835) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579116744491030) (lf 1761367) (lf 62129856897071)) (node (node (lf 2886000675) (lf 3441021) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 123709890977949) (lf 140754200363224)) (node (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (lf 116561924366530) (lf 123709890961617) (lf 3219847))))) (node (node (node (node (node (lf 141841429446674) (lf 3326211) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347790445215167578120) (lf 123157785346106) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 5302214727) (lf 8121098345)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 1540282755446259734) (lf 13503521126143398363182)) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 139103322218709) (lf 8523849851))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 2080894) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436399685) (lf 13134568226422340206628)) (node (node (lf 819742003801809042) (lf 3440955) (lf 819742003801809042) (lf 819742003801809042)) (lf 1369155862660497452) (lf 16040845519) (lf 1117020816129425576)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (lf 11511308765289750265880) (lf 136903762026649) (lf 140203773452495)) (node (node (lf 125905424130211) (lf 126454038577176) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 53332690001999) (lf 141304224522429))) (node (node (node (lf 3422773267) (lf 3326231) (lf 3422773267) (lf 3422773267)) (node (lf 12550758563) (lf 138552827412566) (lf 12550758563) (lf 12550758563)) (lf 13758980291) (lf 61029808365607)) (node (node (lf 119307280507017) (lf 3342663) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 131956429430988) (lf 68727060930637)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 14832853147) (lf 132507192074449)) (node (node (lf 56628003266595) (lf 136350717116456) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 123710025195679) (lf 141304358887647))) (node (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 62129454243941)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 1531274456545656852) (lf 139104396091621)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 53332555767885) (lf 203417839222834)) (node (node (lf 819750800968704162) (lf 102266795671606) (lf 819750800968704162) (lf 819750800968704162)) (lf 46734412128323) (lf 1843297) (lf 141304224751841)))) (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 5839118407) (lf 6778806307)) (node (node (lf 47832446984211) (lf 3506485) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 7449731143) (lf 132506789404901)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 122610110881991) (lf 16175194319)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 139103053717709) (lf 8523833403))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436383241) (lf 130307766132901)) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 7583965263) (lf 16040960171)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 1117012018962530456) (lf 62129856946281)) (node (node (lf 99517413531813) (lf 139648178307096) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 69825498701855) (lf 140754468700348))) (node (node (node (lf 1220755) (lf 3522841) (lf 1220755) (lf 1220755)) (node (lf 7315234859) (lf 126458467762266) (lf 7315234859) (lf 7315234859)) (lf 14698504387) (lf 13208337187768711561254)) (node (node (lf 7969714099905612644488) (lf 3457353) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 1745043) (lf 13429734148748914294828)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 14698504347) (lf 141303419347153)) (node (node (lf 10847144907794660253730) (lf 102266661453876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 6644359235) (lf 140202833862863) (lf 140754603065566))) (node (node (node (lf 10182981059645553156114) (lf 3408169) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 66528037642343)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (lf 31339772698647) (lf 14832804037) (lf 139104396091565)) (node (node (lf 123156108132504) (lf 3506553) (lf 123156108132504) (lf 123156108132504)) (lf 33539064504365) (lf 68725987057693) (lf 25233924152)) (node (node (lf 1035927981531652258) (lf 119858981978166) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6778626117) (lf 1585320401457348688) (lf 1157564759124410592)))) (node (node (node (node (lf 1245321) (lf 3178761) (lf 1245321) (lf 1245321)) (node (lf 128105521160359) (lf 1753174) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 1876069)) (node (node (lf 10256777044239291965458) (lf 3424567) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226791) (lf 14027448519) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 9298167940976811344028) (lf 1711436586065690716))) (node (node (node (lf 1695919) (lf 3178773) (lf 1695919) (lf 1695919)) (node (lf 1342097980676988962) (lf 138552693194836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1477237857751433224) (lf 129757943210148)) (node (node (lf 31338296188951) (lf 3277119) (lf 31338296188951) (lf 31338296188951)) (lf 3959857203) (lf 62128917192781) (lf 15973843114)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 12765696389844770185290) (lf 13577312605488510992432)) (node (node (lf 810742502202319010) (lf 1376296) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551833775) (lf 69825364451407) (lf 2089087))) (node (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 139652607492186) (lf 4094009381) (lf 4094009381)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 1794243) (lf 16980517101)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550600218) (lf 53332555817037) (lf 9445818464107210014896)) (node (node (lf 127004935774371) (lf 119858847760436) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 140202699612319) (lf 140203706269886))) (node (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (lf 15906480325) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 119311307415701) (lf 1957999)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 105181121531399715726917660) (lf 141303956185273)) (node (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 1585320401323032608) (lf 3162371)))) (node (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 1884262) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 118209782161559) (lf 3227961) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 14966972619) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 123709622509721) (lf 16040911055)) (node (node (lf 10773132750418941878306) (lf 117657945423896) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705591) (lf 53332690034775) (lf 14020088513050138345532))) (node (node (node (lf 1812111379) (lf 3162391) (lf 1812111379) (lf 1812111379)) (node (lf 12550774955) (lf 125358687682646) (lf 12550774955) (lf 12550774955)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 10330428900450345582600) (lf 3391811) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3691405347) (lf 132506252353741) (lf 1941613)) (node (node (lf 6375596055) (lf 3539303) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740264) (lf 12765696388745191309338) (lf 132507192107241)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 105784551419033653416149022) (lf 1720444884832075838))) (node (node (node (lf 46731190509587) (lf 3277089) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 51132995510293) (lf 15906676941)) (node (node (lf 1297054836638056472) (lf 3506547) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105016045559963) (lf 68725718605909) (lf 9445818463007429755056)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 1663171) (lf 8265145767599913156766) (lf 141304358969585))) (node (node (node (lf 954848893111279762) (lf 3309867) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 52232641372183) (lf 69826572574799)) (node (node (lf 3422871587) (lf 3473789) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 139103053766869) (lf 140754200363192)) (node (node (lf 57728185999397) (lf 1523770) (lf 57728185999397) (lf 57728185999397)) (lf 125358017388738) (lf 9445746397716005191888) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ba63bc32d05c531d625c873498e712e439e4c718cd21daa637c4130c9d31b61f7862498d70f94205843298d31fa43d54adb8d2a1f943bf47fb92ea1fea3fec7fd07d62b6a55dcabb0061319e203850498cb022c2824c6380c60b4a630c06709c9317e0c786bf163131760ee830c9037206c0104c5b8b3a181262cc3210edd2a86550896898af019c2714c558d02314e1f886248ff32d6c31247f78ff21fda628c4130a01313e3b5806712de2d7c2714c4d80ce0b4a498c3f10c4a24c427048d380621c1c417891112910e4e4b988d287230e4c011839098971ebc3d68591174131263c3879b12ee20544c28aa8988f11cc2378634988b078432f4c4389a213242cd4c418e2e078432d4c3f9602114260dc41f183530f623a83fc9877029401c4c398cb230de32f871703cd30d652c851d147d100e23a8402985330a4619c68b0cfa2702618c7170eb930be51f8667148130a66148a66985b0c74615c013017d30a634289c497e719ac34289c2959b160c566488997e62222613c70b0cb130960df820898472be43b54c2183aa0c2260fc98b183b2e7c3b548cf92aa233a60dc7150cb1306635f8634982f06fc3314c1583c60c22609c59f0be130462038662981f0e7c5dd4c0d969e259a605c8eb10231db4408896e981309ac0144c07837e196a602c5831555300e19c878098030ce43bf4bff837e0c225fec79717f72d0c4bb4bf98a421e0a5fbc70d16092fd64be879697e725ec4374bf1930e24aa5f7c5a917762fb6595850097d725ac4794be9930e23ba5f3cb1f125522de01883a9105a251c45b4be583661a7431b48af92ea22ba5f1c6d70f552f860d9869d17bf1b5431b4ba5907e25cc42d491389062e92485c973121520c64898809806220244184bdd86e60d525edc4b90be92f662cf853a97af0c3c3c048e591ca25ec48b4bd5897210da5e9c32d0f052f461c287b290eb1ba40144813902621d25e7c7030f7921c64b58870979b055414b83c097431bb45d04bcb953e222a5e4ca9f11cd2f1e37c8bc58c16192a5e1c60b0c9d2f0630586f90cce19325dfc1dd0cb52ef61d88364977716a43e04bb98bb22ede39387ce976b1ef45d9cb43122921265d1884896db1f445b687d2976311fc21f4baf852e00e2406c80d12312eb634a877c97570cb43c04ba98b5a2e9e2fa8ba5890a1ef2456c8ad06fd2e8e4bd8888925b25ec4964ba18dde00a2436caad10d9213648f884c968f2a6437c8b46973f20344b4485192e621425cec7c109221efa414c03101ca20a4429c97510a52e6e360866716312e6638687d0972f140424787bc972b1bfc3de4b93870a0d925c8c5cf171f1c8c3e74b8d87f600a25c5c32d060d21ce4468209101f203c4394b898de600a25c3c7130fa12e163b88b838f362e064b38b7f92f625e25bec51b0f012dee28d877c96f31a443c1480b901624da5bbc5a30f812cbe597820896eb2da41684b7392ca1dba5b8c70d0f9d2246409889096df14745914b6d8bb61c6c01c4b6b96ce23925b4c88916cf202c4b3876e96cb2d143b74b638ee2259c4bd888905a92d862728b5f902223aa5aec62916b71394498c93112aa23a25acc4e516af0b545aac8eb16a7247c4474b5191962d3e4bd88e4969b2d0c4644b4b866e1e0a5a4caeb11192d1e3df8b4592ca2d0e4c3898496832be43b84b3f92d225ac4a848039006039259ec5590f352cee208864a9673233c4aa896c90d3258c4344b378e16196a59ac353114720544514b33902a25943b84b2f965e21ca598c6910ef9234640888d0965f203c4b68770965b1b743d64b2b91e625ac4c54b2780622c9c4144b298b62105c2804b278ffa21e411b4af78ee221f657b88889007215c401887d046d2c96196830896471fac3be4b21856e0dcc1684b1f930e24d258ec47500512c6e1f886289633182c31345998252166423584790d752c5e3f085290f012c062358b00962b18e431b84770dd600a2589c6390c6e11dc1fe4b11894a2c1a587c729094a00e2586c2470d792c2e0eb86990cbd2c2638586bc960f0a6c01c4b058fbe1f3a581c98710d92c0623687aa95ff0ed41d9803895fb1c6457dc7db0f9d2be64968af792f6259a57ac091011e2a9a579c9a300ce2762578c8991277255449d4aef80ae138a576c18f0c752bae407893095d3022c17b4ae787e21382572c1c505e92b8e04580670a06138c56bcad711dd2b8623c86b495bf175c2ea803895bb202c44482d295b71fec0034ad980c2138a56bc81511c52b5631d86350d3e06da569c81511de1402558c007033a2ac2568c4d9159f135c0074acd8b0200a2565c38915552b261c4838700512b1e35b86bd04de11b40144ac58826192a561c0ed15552b062248028957f1c9455ec72300712aee4148ab9804220763fe881c8fef1fdc0034ab7889e1aea55ac06100d22ace0038ab180421fdc4b9881a955f0bd44b28aad930e224a555c6e50dc600a2554c39f0f7d2a9e0e481cb154b001c01887fb12ea20a2551c82900612a863cb8a9f901a25f254ec957130e259254dc3d70d692a66337876c952f077432f4a958cf61db2549c1a505cd2a4650f8a8f94422a36337876a951706cc31c4a89950e27a45448319036626da544c30f05c62a1e4f48a85862a2742541ca8314d229c43338a7695072a0c532866f14cd2a0e334867b14dd) (q (ReplayFast.packedGroup 6 0x20ce4948614905f249430a482d924e1852249c8dd09250f4e45f83d2822b216408a4049906a0122412c833009100c64178030904320b40184021904a008240fc81f0041201e4108020800f201c0034805900a001a400c801000d1ffe3ff800699cb199c6724cb38d0a32ca5f3c60b17cd24c633589309c131dbc52f4c538ce2314a607c78f181d2fc63368bf095531e3c5544e078f0e1efa6dac25f1b69381612e82b29c07009c1cb4e01883e198a6ffc44d0d6937f63ab849b0ebd37ee21387349bf3113438f86b492d3262c4b5896918e137de22684a89beb0c4c574497992f21dba6f9cb651a99222e4b5888a9be325ac4b4876e9bdf06c431b4ded92921c1a6f5c6df0d6a11a431a497992f2259a6f4c11d06c9379e0a783649bcb016405c4de38db21b6c0144de195561eb26efc23f06c5209e41380309bbb111435a4ddb8b8a1f4a6ecc5cb0fa50f1e21a8437078e0fd26ebc56f1bab0dec3cd4dd3850e0a1417a4dd1874e373e2d787c09b9b018c1bd82d29b9704441694823804224444114dc98b6614026e3c559145537163ab84730eb9338625c8ce11a99370e15a808b06260be465485069b83233c21a4d9b9b361cd26dfc08505f136f634f87829b771e1c3cc4db98c1628ba3fdc7fb000d20761528021103a220a461c963118536de13c827705e923064ba88c091e725ac47985029b6b06240dd4db3890a1cf26d8c18b06c536be37b865a930b261439b4dad8f1215643cb4dab811626726d4cb2b193525e64bd89790f31369e38e87d69b4b1bdc32c41c98392184c3264cd38b46334a6d1c24706c536860ac85f49b3f1a7c3bf4cdf8f0e1b043cc493599be24d26cec7371b371e646cccb7f129d365e1b5836302362b1a43ac6dd0d6d1bae37588749b2b1c745184d9383ba0c126c8c2bd073e0d526c7caa913d136360f1830c877f2c0401443bd877e00cc1de4d8b8cea104c3b58c9f0a0d35064be89190ade35043cd4d89874e361e2de87c09b0b33845544d838ec61d9469e87be9b03108424b84a50eb135fe1d78b1096eb1d8c5ba4d7d90fa0b426bdc5910b1e00a26bcc58b0b1a00a26bbc4810a0135ce0128027071d2f3628c830706121f2c5e64d6d82aa0f026b3c2e705c6049403f4d6188e61302498c60b126132563508c8a96db35b43ef8b6d1ae60a3438d87df0f9e172c6b68d671ac232524acc9590ecd35d621385ee9ae735b401c85db17ed35c62708b51086519865d786609adf1c6c1d987d09adb176457e4d6b95ce28026b4c3b90fa5359e3ab875d0dda13026b2c3b70071358e15b82b513cd35863a684c108e21eaa6afc3b90bb61f4a6aec19b1aba2fc2413c973104d35765a482d097cf192c5f38624994f1d9c65385009ab71fd43e7494592e625126acc031012620b44a388449aaf0adc1684d559a6614026a9c66707e210c45a884e09aa31f643e74d4f8fbe1df26a6c78718f5352e3c387969a931b041f887971a8f2f2427048e792d6239a6a2c7610f2d350e3ec8d0089ff13fc21a492f92d624ba425c96b109534f669e898c9993182c3368cc899cb1e1c3608bc719ca1e5a466c96b1199350608585f09a7f225c17b489d917a227269ec93b0c95314e30586c118a534ee37b86b69a730fc42744cd38f1a334a69bc4131a6b14043258d33927623d2599cb33126934c65a287bc9a5f1b043cb897d12d625a4696c67b0ed534ae60e897c9a53075c32d4d2797021db2692c3990609348e348865a9a43101c5f64d1f931a1cec4a9c95512a534762098d1b897210c268cc6871a2f1dac68acc0d09c12d4e0d986930c7123ae4758b5305a5344e37c84131a232fb43de4d0f99520bda26dc009001a136a686c6930c690bce17986509a170bdc57a82f4905720ac0184d098116341e20985049a0b115c21f4d038d1e18d2680c71d0f9d33fe3ed8b7099fb0f3421f4cfb806220b44a3885f02bd33e637b875a923b247c48e4cf797021e8267ac24706d533ce38687f499e31e2c1b9879a99df0ec43e84ced97d224525b3cb6712f12c0e3b382091606255a675c6f90f7933a654a86c11541339e65a865099cb2c7c4bb4ce3930622441684ce18e6a26164c28cdf930e253266ec07b01a9336e5fd879a99b31e5c5fd87bc99af2a843b64cd58df219bc669cc1f0f7933465bf8916999f0ccc0694ccd81ae14ea665c33f00f60d025f8c19b1631224e5f888929993066c3144cc78a42300a662c1f30e6d330e58f88e299831a1c65d880d0ed532fe03382d4997b07143264cbb897217ba405c1c50ece1934405895899730bd465bc98b112f25ac44b4cb5931624e64b589389967066c1688b49163532c64c78b5f09c132be0338b6b96d6138a656c6d70f5932ae02b84e691df104c40ac4b90a0223bc40a89150bdd32a647b891f1135329e478897b12b1329620983f115af140456b84e0901b20344b44ca391de205448a85f099431c743e84c9d8646327264fcbe912c9327634687709937022c2814811902223da64bc815010a325a64cc8e30116205464bc8ef0a05324e64982d2992b1b5c3ad4c9397d2221a648c4d901ed323e37b87ce991b0cc41844c8b866e1dfa644cc230c4d321e57c8626953b1d9c54e8770990b078c3314c8383c6197a640c57b0f5d31fe3ed87ac98fb1f6c3d54c7b8b521ef263cc56909c62f243cf4a9f953e) (ReplayFast.packedGroup 6 0x2d3c5f48d749b2b39cc2f74ba5974a26e44e98a35056e0c7c3b7896711fa36543e74ba5974a29144dd89d51c8628f25d2ce09174a26c44f089d70d0639463b58e6b12cd2e965d28e4d937a294c721c19b063e1dbc7328966974b0adc2aa8e4d138e390c45f8921122a259447b89010be21dbc62c85030a760c545d24e439c9a390c3e74e09937e297c4ec831f056e1dbc4b388fd1c121f3a23fce51145e29ac52c89db147e29346a88555056e3a4c5a788fb11fa138c270853707a2018422b8e950a022fa448a85ef08fe3a3274ac55509c2115c271806107a2121c7464e93856e155447889170a0217bc74988bf11c639ca749c5550bde12041e78e7311c622f429d853701c21154746ce8d0c26397a746c71d14c939ce21384e09ca3394450a4d958c163652728ce73148e28ec4ea8a3d1aa20adc2aa8ae711c622fc3058e509ce7286450d89d10aaa0adc72689c91aa2390c729c92116be2b9a721c60b0e3a270a70fc4df05ad38263058e529ad738d46b58e851ce6387c3e0898b11ce2e7c7048e8d1d263a2c4dc8e4314693a4e5348e4313813a4615b88fc9d1b26f45298e439c861dba704c9bf14be390c7044d6b9c6a35aa739ca151d0a38d47398a3f149228ec7468a3c9ce73a1450c8e7314b229b42aa87c11d1f262c4c788e717d635d648e84e11aea1402739ce7313ca2764746c7c10aaa39c44c54e739ce61f045318e4d139539ce4c5898911ce39cc745c55515cd39ce53089bf033639ca73bc7d31c6a39dc6b5ca071402284c5048a05140615547458b4f1ad5391e72380e29d1728045038a051c72155447889171312140428185ef0be21f043de848102620a1c41088571d1214ec47f88e71ad53a2609880430202038a743c3330efd39de7428e7713a13a163c7879114ad39de73b8a149d07121c21f868507de11643154e779cee2872740c3a11c9139fe2808503090e109c2f7891516861f047068e7d8742356273bca191cee26da73dce0d1cf323f44c44e779c6a285c7268a1a9ce70adc4968b4f174623f4306860f1ce60c3c3bf86651cd30fc47344e758d7e1eaa739c2b705aa355c034806106da0dbc3ff87af103e154c7304e4d8aaa39ac47889170a0617bc2f881311c9a0c4418e8ba50a7623fc738c8e715cd2e9609880db01c2057c5d280929c9b066c738860d0c1e2b9c47188ed117a224429d85371aae036c07084551c9939c60cd82b711ba24843b388ff16be224429d853709c6355c06d845500ce0dbc737c15f1cdb201c42f4e6b8aaa39aa46cc15f087e236442f4e6b969e2b9a734c62b09c21afc733c5530f55399615b8b4f174623f416a8d570c1a183c034806106de1fdc40d8e638ace39861f984e09cbf10fc72ec7ff11ad396e30588fc9cb327644eb859f13a9395e5168a2b0b3e28a272ac60b1ca2167c729c71d14b5394638e8a409c8b18347224e4f934639244d04e1f9c6a29fc5368a631396284c70f8a3914ae27940cd876b0f22155418f82b712ce345c5a78ba311f623f41f983eb09c60b4429d860f007e040c726c36f1565392e42d815e9c9315542f785f11226208442f815f0202042429d84e311ce23fa723c8531545390e18f89d313b2276c4eb86830aaa1dac669896712ca25bc5a788fb17d22d0c48e853b0f82037c1d08e429c8b183c5524e4393a627644eb89d50aaa140427185f10a76140c2478109007e02c4551883900d5390646a843e975317c45d48567157538fe4db831f13a138f671e8319063e273271ec9b1062a26ca71dce0f1c731e3c3c68a049c6f1e3c7074e359c6a38dc52585b3147938de2d185a9147538d65318a490b3e295a719c2bd05e938c62ec8e2f8bb600e2716c9b70cfe2882715c2471b2d38a625b84b11575389e04585069c4b38944d98323132d389618d83191325388e0a780f89c430c8c009820c9c3f29b434189ca9c3b0fec31d4e1b852a0a640c64e1983c2198a70bc2471bc61ada70acde30d69384e01b849f0d7a249c1244e0f9c1e27fa708c39f13d1383e4f48e0d873e1f02705c4b9002610d2702c4a70e56178601985e28bbb178401a85dc9abb1d143a586b4978f1e2c3c38a12930f054c054497b8ec6140c65482f892eb054c056497394b21564526496b9342022c4f749638f121e2c50249478012251a4b0c78b19e21e5c36089da92bf0dcc3c586c112ae2f2c3cc495d8d6a249c37a495b8d6e18ec492c18912492566344876c92af066c59049558cce270a4a3c07512530b9c172826b0371249e35a82630d79249612f81b69247066458c491f8cda3572488c667178d22ee1448e04804322ec01040079176001a423c8bb108d00c64888030900b24444024821928e2082403c947100d20064a3880091b3251c46c482f92c620ba3ffc9630ffd227e4b1889e90c7258c431484392c6210a41dc963107518564ba8614920b25d448248d592ea235243cc97510f121864ba8860907325d441c483592e620d2459c973116521de4b98876907f25cc41f48dd92d6237247ec97b12b10f4e4bd83d291f725ec47e48a592f6229245fc987117d22f64c388fa809322f402448ab917a22aa427c8bd109d045648f8114904b247c4124901923e240247bc91f11ed124e4aa84928ecf25843b3492192be1d9a46ec95b0ecd22fe4ab876690b325743b346159246185241ac9210c29))) (q (ReplayFast.packedGroup 6 0x246447384e107e23aec5344e3b9d0a1ef437b87c107420e8c15b8345142a155471d83491dc2148475d89a48693155415b831d00ce315c47188ed117a224429d834905a538ee0cd8e3b0a423b647278ee59ce2246276cc31d16ad38ee3c0830f16ae3a0c71d4b5780ce2d5c62b4bb1931e24744c488fb1316239c15b83451db228d452985550b46237462b853b0a6e036c07080df08722ec45348ebb0dba1eb43d586bb0252098414a8595049211d40c4863a97630f4430787fb000e217446d815f0be611545d84ed99da63b6450c4ee38aa632ea76cc98f123a262c4738ed9142a155462b8ee10a4217bc4d284b91d6e1a6c4d44ee18efa3a0c76fcedb1d5a27a276eccbb13513b6e50e8691143d3b664c588e71db20c3c18e87810a423a2c4ce4ed9833626247328a149daf132423f4ed58f5a1ebc2c88aaa8da31b4401089429da7168c50c4ed182be17da767c1c303822a92698cd310ed93b362ab8ecb896617ba764c6390c6a3b1e13681b69d8b1dac5114ec3813e0c1a760c36f032e0b42740c20d041605d40e84d958bde155c1e346438dba190c6bacd7b0f55190e37987ad04d6098431d86b70d760fe42508c3e89eb3a843de447f88fe13d45128e350c86365453f8a631396292451c8a571aea27926cac6431c6a3a146ca8a29148a26ec51d89d5147a155418f876f12ce25944b78b4f11f62d0c48e84e30a761f0403380df1d0136563218e351d0a365475b48e591ca138275fcad312c936563328ec11b2a3afc52f4ec18cca294c75fc76b12ca2d0c75f4d958cca3afc4c5898f11ce2fac5cf891d0a021dac51a85551b293afe3de8ebd8dee3aee36e86b51d731eac755c7ad16023ad2321ce350c86298c5248eab1d6d190e71a8e850c8628a451d8a3d0aaa3adc34d8691148629045dac6f9176a32ea321ce351d0a190c75bc6dd0f561eb431a84751d6b04a42ca4eb390022112758c1e71d4f00340c38b128c871a6c32189d313b2275c75389df0aaa2052321c6910d36190c5288d13149d39fe59587bc8c871a4434d864314ba344c52d46438d36190c62888f111ee2d3c4c787bd0df239fc5198eaf80ce15542714e7f91ee2fa44c789150f821ef41d183a10df2392451946438d221a6c5188a6f0aaa32ec48c891711ce2fac47d84e309c214ec29b806700c2037c73f44f588fe190c27a8a249d5b38341cf83111d53071475444f59c6a13d45318a491d561b7431b87ab0f5a09ac6bd4eab8d361a4453d8a751ccf104c2808be9122a32ec36e8e669d5332dc7194ea78d22104c4ee44f5943638d450b8e8509ea2862752c39f05ed13d627a89b69d4726243de4dc1894a108227acdc114421b9c34d86351d462eb427a87aa9d471a6c373863507c2287c20986790a0223d447b88cf131e10c43de84ab0dee1d526e0cdc1131626344c78beb12a624742808503080e1a2c25c840f082632ec2fa8a1f0ab6155c0988e950dee1cec15082a3157537063e087bd1c221bdc37c8a1f0d223a543bf8407066614044cd88f50d1612e40098dc09d43287c74fc6f914413a5634886588c8711fc4e88a27142e26dc71a86431d2a262c74ccb9f1d313a567428e9511f62e8c30b8a231432137450d8e9b863e1f041d083a30f7a1dbc4b2896f17d224742808503079e19142478e09105606444174643856e3a1474d89c7194e23f4203896713121dac3de86650c861bdc32c89c29d370adc7428e9a9d2b259c74c447f88fe28726b5c2a10e7511fe2ee834508fe35ac50b8e9513a13a761d183a115753a6e45f89651d33288c74bc31f0edd3a5650d8e351d0a289c50c89b709ba066c511831f0ede259c4b2896f174623ec5f48b43123a14042818e090f8135ae71a8d6b142d3a4e05885f09ad735ac50c4e8d8d2a1dfa741c7810666266a6b5cd6b143539de4cd8e5d8a4e396619987809ad735ac4e84e5581c22aca6b5c9b71d0a35ac72a82b71cee066c72c860f0c1a262c4c4892f17d623ec280853b0a6e038472e8e829cab0adc72a8e7791fa262472cc7c1144d39562a98a25144e183c306819b056e2eec4c5898911162fac45285030f5e0db416b8d5706aa00f4188831d01be1fec42080929ad7066c15b84dd1d0a35ac45f892111fa329c48a888711ee24044c48503144e382609e83a10f7a123c4108827107a217c72a853b0be2036c7044e55856e156c2ab881b06de0b5c6ab803d063a01b26b5ca250c1e18340cd82b709ba3a146b58ba311f6395429d80db01c20d2416b8d57063a01b43fb88369cab154c0cd87af06da355c187831d0f02149c4cd4e098692057c18e8d569bdb010c2a04d6b8c163a14478891713121404281813d1ad617bc2408a2707421ef40188cbb1bd935ae47885030a023a142ad84071312245c2078a270c1e183430583a10f7a1bdc50f813d0cb21a545108821154612e442f87fb0bea021c0af447f9cee0e646b5847f140e28044da8a09140a28442aa8e09141e1a0c721c3f11a2d38265028a071406167c50085551aa21c746528a0a88ff11fc72b8e6b1caa2e9472c8e091c9a292a704ce090b3e291472189ba9cab2e9472a4e6b94b228fc2cf8a4c9cab396415b8e6b148e28ec51e8d510aaa39547294e6b9436167c50c447f88fe2e963c88a1888ff11fc5d28a2f14d2270452c89db147e29346bac31f0aaa1dbc4b3896512de) (q (ReplayFast.packedGroup 6 0x3d5615b83731042209c42b8f5519e21e642b8857310362cd675e824f166a221a7aac2b712fa25dc44588a31e9e0d527a9c56919e225dc5a187c10b5a16bc3df8373056e228c1a9828106aa25f4473853315b2208442b8f4301c93d4603482d69e9f0adc77f82d300c203927a1c06909c539c61a2847f178e3d0c7388a1a9e9b24ec42c4f4b881e3d1a5cbc5bb172d3d2624785009e8f16ec5f68bce9ce326dc2b48cf112ee2d0c4be8f41063a38444cd8e71192e3a1c50b8e9f1a993c467888e109e8726dc1d083a30a663d0c52f831f0ede0c7c15b837312ce2dfc5d188a519e21e647608d571dfe0b4c232819100c2206c428887701ca3d1611b83589e873bac7a0c56919e2260448e8977168625f444588e707420e8c15b83731aae3bfc75e82d30322018479fc3e71e1316b478443e7904e0f9c551447f88fe274279ec9df0df2277279dc7af0f5a1bcc5664f39904e2a8c76c8b6b00ca016c1f3c81b07ce1fea3fecf37117e18a416187fc9e6f183c30687fa9e6b16a4281447f88fe286a78bc4910f1e16f445f860f0c1a3c5a23fc47f14493cce76c8c569e63010c04b45ed911e21345af888d119e019c00983f115ce30b42f684369dcf0f8431c4e8f8316092273ec3a31cf930163b7896717463af477f896f123a25945a1878f03220b3c74783a307421eec5d4447f9dce11fc77e8c05144d3cbe36e86369e5b23ac2714c978a423962602cc97180a3cb471f89c69e5b301464b8eea9e5720ac421809300c23c3e1f884e497533c3c0af8ba884f70adc3b7896717460b540338ebd1dfe25bc48e8965168625b440787bf0f8216bc2d6827b104e2a8c42d881b1db23aea13dc27b050a1a341024f2986a63c9e11886b69e4b09ec1428204905b23f427283cb105939963b78967169e3992167c76f12ca2d0c3e085ad0b5e1efc4b38ba31dfe22945a78191056e3c944528b4f032e06440cd82b70ace3b644118aa311fa1c14140882d07960d4c16784e49e4b3c5478b84e11e430f2c47e4f1790021ffc42b882b01ca0a041ad4e8f8ede259c5d18eff12ca2d0c5a787bd0f7e16bc2d683a11ccb209c4158aa310363b641f38f150ffd301664b8533136e3a3c60285af0b5a16a4511876f12ce3c5c3dd8e651e423c92732c19b1cc93c963b7896717463bfc45282b70f5a1eac1b6855306aa0d4c78a88289e2f1dbc4b38ba31d7a3bfc4b7891d169e0adc3df83a1104e20ac551885b10363b641f38f150ffe064416a80671d77057c75d4f1580c22daa1f3c3e709c1301674782b70f820e8c1d08a230ede259c4b78ba3123a3bfc75e8ba91e1e057c0338f15180a0b4a787c85b10ba209c76c8f09922617ba747c98b1c5b2e7c3b78a22992f26dc716830f06220c7464b4e69922e32ea64bc9e913363c3c3bf8a17003219942d48e691232262c3de8e9f03360fc474785530f5e1eac35f8aab0c560494090892b192e0332747cca51976287c34a8a209cd3199449788e717d614042098edb033639a2716cf091e2626dc7478f171556160c7168f238dba2872716c7af06da355c4468aeb0d7e1b5c7168f1d87e218aa602c36d180a1eba78bc6f7068a1eb43d5836d0aa6160c6ab838f110e223c125826716862d7c48e8e0f0f820e8c1d08f1713360ccc3bf84e107e23a7a78bc5f10bde05742558e290eb62882747ce8f03363c5c2d48f1d1e431b7478fc4d1147d3c760cd818f1e37287474f86369e331be450f4f17856e0d147078a1d1d3e1dfc199899b0dba3c563d687ab06da154c78a4e9f943a3b6c34d8e9e9e2b019c169888f16be315a747cf130336287436e819b143a063c15b8e8f1dbe18da69cc0671a713c267848f138b523c2e2688a169e1326dc3de898b11163af47858f0907461ef40cd8a1d0dba2624452898b112e0adc3d68e8f06da27a41aa813705ed3c2e4db8f0b07421ef44c5888b1dfe0adc7088f131e13355c1b68f089e2726344a9819b143a3a3c35f86e7144238a40fec73503fa1ce2747c98b11161eb43d5836d0aa60b4c74780671e23285c787c99b0a423a0a785c5330f7a262c4c488a511163bfc15b8f0906da0b4c1aa806100ce039442b885110b6057c7854f0d8dba1eaa785c98f123a201c2b385f09e131ebc60287ac9e0f1cdc39a82a11c513c1634d877e9e0708f435b4f018116264a77fc2b706e201a41694efd8f1e289a77dc2d302060d5277cc0130415305e60b82089d8f18e431a81871d8d3bde4298879046e0d6401f80e49de31b547784ef58dc218ea779c013086d3bc634786369ddf1b0c25b87349ddb057c2f94eeb863e288a57bc19b0d062bdc6ab4ee9833618aa773ced708fd3b8653c86f914e53b5e2658a1490530a044144ed19c9a0d5223fc47f13a13a163098aa49c9f1574730447f88fe286a726c8ab132111fe23f8a269c770db45964bb18dba18ea23fced708fe3a144db8bb1063e38ec2d185af0b5a28ac52a8e4d149a1dbc4b3896512de2d3c5d18b43123a393c551882710b63b0476c8c5709c2138c0348ab908b63b4276cc56b0ace2ae2760c31f1d7b0adc7604ebb896617da71dc9b7063e28543b7896512de2d0c48e87bd1c7639345268ebd14a939363b48e4c9c771f041d083a3069239225d8ca251d0a2ec47698e3a9c9f0e8475e87be9c77286474287bd0dee1f041d083a31c7628d42aa83491c92) (ReplayFast.packedGroup 6 0x2e8c16782d49f0f239c62b4f3f8b5e16b41d08f270b523e2a79cc78f056e2d3c5d18ad91d7a0b540c88f3e9e4f019c18e82b718b23b044b38b4f17460b540c88f38980b26dc6028e99942a3a645114ebb9e4e0d6274cc78f0f820e841d18ec11f0e2ea674b896f123a2ea2602ca151d3214cc511827b863e1e3c602827a9d333a6475d85a91f0e3e2e2688a449f0f0c7c3b7887d1dfd3aee48c8ebb14463b0618f8ec09d770e842d685af1e82209c55c885b1d753dc61ba8799049e0d4a6b5c7011ad53d061d183a115453c46489848f08693a9636689229cef0af4752447f88fe2742710c7c107420e8c3cd87970bde3c241ba845f15752da63468e20955f19dc0e288d9955e1db22f5c97d12ee22f429d853701c20d3c2458e4511b911fe23f8a26887710ec29b447f936e2da42f5834508fe2f1c188831f063a23647a08a4b13e2297c4d18e5d1e2228b43e0855f1ced3d061a28bc71f1227bc52989a11ee23c446e38f869cef2fec67848d994362da418e85eb08fe236473b8f409ee327bc72e89a09e833bac5b448d9868a2f1c6e38cf112fa25dc4c088bd1686247450c85a30f7a28542d188e707460adc46e85370a76122c1e880db09c217c42f7845b11b13c4664b8e349b8f15a46e34b69936e2da450d4b35914a2cd25b4c5eb068a11fc5e38b691f1228625b4cb691122260c6788e2d8ab228625b4cf4116d20e841d182b706e63af41698e2d0ab2168c6788977130222f45a1891d1f1633c44c0891d12ee2d0c725cf090be2209c0848e4a9c5b0e7c4f78f711cba3c444d04b6996d215647168cf09f173de47b3c5a31e1217bc5518ab908aa14da5b4ca5316ce2da46f88f669e830adc1b98f411f1228ac2b48cf112ee228c5a183530f7e1f045ce82810b5e3d527c4c5590b463e1e6788bfb0f813d067a08a149f0b28c437c8a329f0710fc01088da9f0304dc02180e49eff2d9c67845eb8bd6289a7bec40f0a013d7609e813301793bee305866d0c5139c609c8f60966b00fc1ac890784fe08da2f5c5eb1435222615b837319e21e642328b350aea041c088835505a6222c4534849856e0dcc678879908ca191c2ba810d0222373442480be8aeb15d4401c807120d191e0cb8ebd04aa222410645eb9ce211fc2f589b7056e0dcc1a28bc7142a200c187831f063a191c3e0898b13122fac452835506a62dfc2998373068a2f1c6788dd70f3215b41278a230f023df47ae46478b52191c7ae878090073bec4014f779eee3bee15b83731df5200e29982b706e63dfc4be89771116228c5a18d571d7a0b4c1aa83530f7e1f040c8803f050216bc4014f7f8a663dde15b837319e21e642b68b351eee1f044c58989111622946ab835506a6206c0c88f6110ee00ac11b4f7d903621447bdcf6301ca04dc2814efb9bae25f44bb888b11463bea7bccdd7179637327bbc5ad0b5e0adc1b98cf10f3215b459a8ab910462a8c4a08f770f7e262c4c4888b114a3d841aa4f77856e0dcc140870106a61b3c453888b12ad2cd615b8b348bd717ac4db4ecb8ada3b2a7b7c177049a08da2f5ce71068a11fc5e385eb1ede285418e8e779cee38427baca9f0f313dce01e85029e632ae47988aa29edb20847b6883d000201b27b7c47f068a2f1c7388eeb0bd53dae0cb82d69ebf2174551815f095a17d27adc09b0071191e2d484c9148917ae7b585330bd6191c788c373056e222c1698dcd1aae064475e83a107463c444bb898111462d0c48e8f5b07420e8c15b83730ada3dba788c373056e222c6e689571d7a355c1d083a319e21e642b68f611036208c41389410b5a3c441ac88ab13221ef437f86ce9e23222c6e6856d103621dc454c191046d191e4458373056e0b4c299864713022474454856f021217c42d48f109ebb146c293899e9153191c4c0891d12ee2d0c451888b1d7a0e841d188a91e6316b478489130ada2e9e73785f491530dcc4458d5703220adc1698ebd1ed9191e1b9888b1aae064415b8ebd07420e8c6788dd70ada3d8440d8ab910ee21740af88270b5a08dc1ac88a9115624744c88ba68bd714cc453897d13163dc44468887111e203c4268f5d19e215b41b987991bae14cc2f587bd06e61e6435f85330c8e132c798464787420e8c4108aa310ae191a798c6f708fa2f3c37f8a3114661a543aa86b51bcb119c26045eb87420e7c1d182b70b5a16a42f588211546215c4228ab9049e0d640728f311bc93d762998f71111a203c443897d1bae262c45383a107463d7c7b98f5d0f7a191e678856d06e61e646eb83a3056e2ae40cb824f0d9a09541ac80e50002000c45f86150c82191c1024f738b52132c2688a289ee325f47b34f6b9ed638b6716897c9edf3c247b6cef715453dae7b68b9f1ed53d6e7b08f5a9edb14cc7b3889112e23dae3b78f69899628d27b3c8a719e215b46eb83a107460adc1b98d571d7a3d840c88f5b90463d6c1ac4f6583222aca7b1c0430a053d8615b8ebd05a6201c01f885701c93d764c5891910ba3d745514ec196d23b027afc98b1232215c428882110b616b47aec91302be17d2738ce71144d3d4e09985f09ce311fc1a28bc71ce23d4c50d4f5b90fe08da7acc2b712fa25dc44588dd11460d541a98185046e006c0cb80e51eaf018416b4f4f856e0dcc7aa8b9d131626244458b7f114a3bfc75e8cf106aa15c47a788511035)))) (q (q (ReplayFast.packedGroup 6 0x208c43f410992821b3a080cbe91191006e00d82b70212040445482d690870dcc6788dd70f3215b4366881a840308044db455781a2034c08f816c840309ec23f855704022892323c0850a050d2625c86f90e6908063f282011442285450c85a30aaa0d241e7c98f123a32ea1a4c5550b461e3c15b87c10f7a0e8c1d083490dfe2ea455142018c8e0f3c5108a151e26263c48e898d12a6262c5f588cd11160adc42d8843061e0c444f488c709721a2c65d873b0e6a154c10081fb0d7e1ecc21b836d1c3d231e4cd86ff0e02006425c8cbb0bea15ac0ac8cfb0262140c50b809f0a42034a421c98f123a26344a98989114a262c5f5889711161e3c15b8ebd1dfe210c25c868b197617d439d87350aa63b6415086bf1ebe1ecc097836d06a9210e4cd86ff0e02210c00c84b90bea0564098850305ee285c4f488c1813e1484667485b87460e8446084b90d1632ec39d856b0546216a460c6ff1042217c460485b9db23d7a421caa310423b6442f8eec879f2884789878f056e38343e087bd07460e8437f86f9142a209c41584d110b6210c50b88c11232239c5f588dd0a06140404983cf00023cac41748c1897217d47d5815e8c8f0adc510864713162854033831d1116239c16a819b143a0b4c1b68e488c8f0c74299878f0c8e1f045dd87bf173a16bc38086f9118e222c4668ebd18c62854413881b1c521a2c46048c78f1e229c50a88091546004c25c868b118e240c44688cf1de610d41f184189207019c18e82b71dfe3af479982d48c8f0e8c1d08a1509721a2c32385ad0f763d04481868b0972019c18e891912a21cec1518ed90bee057479c8ab911962302323c68b0972004c18e878f0f7a1bfc7a086471207222c46685f311830fb477946478d1612e448c895119763b6415186470e79155e2658557144917ce18e8c631d7a2ae22abc27b08fe230448184dd0fca262c4458a21131e24744c68953112e1e3c15b83451432266c2d18527179a38444f4831105ee0bd47568ebd037e287c00c84b90d16155c0cd81f31db636bc39d4557810a0adc16a8d5700ae00f41b880cf00da056441e85f30aae201a5e6c5270b4624e444583330f0619946d0801909721cec39a8c170d7e015c5e68d9505ad2f363328333033607cc76d86510826101c50b809f1799368629383330f063a7c0cd80190972305c02b807905ae2aac6cac36d1dc61eca60bcda101a9240e23f827b0fca288446084dd0f1e28642d187bd0dee13244818a16918311fc13d87e5063a23044c5898f111624746318ebd1432305c50c85a314420c744c5888b1d7a318c4c7891d131a254c466801309721a2c2fa8ecd086a1cec264815b15720a8450b840f1545305e2d187e514421bfc38084b90bea3b340ad8aba918323043c78ed30f81230618e87e509ba1e3c1d183a1143228842d187bd0dee1bfc37c8f41143e2304009868b1f7a12e4446888f101e233c48e84351b2a101c0cd8c169f7b1a2c00986f9143e1bdc2d1831d18c63af455c8e291d9a24644668ef3086a0fbc2038e9f0cb13eee0f18fb9899a133c0074fb7807e0d6a7b5c2b706de3daa7dac6d50c693dfe2b48f7e9f6718ec7d8c9250d753ebe2b58f429c93392462b4fa189723e827c7c68f0dce18da249c55b1f1d10f655c881b15461fdc37f843d09253eb62f885ef0262057c25b8e6c9f5712e465d810d0be909ee13d8a23136e262c5cf8e9684f709ec50d4097802630b405e8059012d3ea63318fa78e3e3e9639080389f1f036c29d427b84f6288a481c9031f1d3e4621f85409f1f1e3c3e083a307421ef437f882110be057c7a088d51072383415b8f911f1e007c1b7819705ae01b400180e11ee610fc4788fa391f61502481c2b701fe156c1b880db155614ec35b8903046222ac1ac4f9187460e84410885f1e821e3c7c88ab91232245c2ab8beb11f614ec28180e11cf93e863458ef29f3f004c219427b84f626da7cec6870ed53bb67148eec9f3717c47848cfa9e231a340098f109f2b07943314e9b87c23bca704c0870ff623f41e7850084f70c7c3c78f950f8209ec26e82b709963a6450c876f12ce25944b788fd174623ec5f4891d1d361404281819b1c113e660ef83049f2f132c50c4f959e4e09ea7c5caab0f653cfe2d48e989b970adc6e54f278996132471a4e998992285a454c8a906b109ee13d8a1a9c93154c7c94829856e0b4c1aa835300c204ec4144d059e823cfc22e8ab8980b2d3c7a08ab9105b0fb4270427b84f63b4c4db8e99142a1e3c3e083491f16294c2b5856710592ea646a8e491232245c47388dd11f6138429b83cb1a0909ee602827b136e2ea47938a149f271b743d94f278ad6159c511882d80ce0c743c787c107420e8c15b8c591d82259c5a78ba305aa066c0c88f2710462f3c4164ba9975228526e5c3711b953e460af8e290be92ea62b58ba914453e3e447891d17b52ea63c787c107420e8c7608ba884f709ec4db42cf9db22a8a13dc2cf04f53cfe3dd8f410e6a119455c427b942a288c2d685331d823b647a0827a980b301479f89b7142a3e2e3c787c107420e8c7c58a229f1b064416a4f8b8f1e3164793896f123a3c2279fc9b7059f0b3c50a4c63856e0dc463142cf8a663cfc1678a229e6721e442982b70336064411b8f3306b6238c07288bf00061852167c067063a1e3c15b8c5912ce) (q (ReplayFast.packedGroup 6 0x10f2754c8ab130534fe1b9878f056e221c44888a31686260c3e087bd19e21e647ab86f70dfe1afc3638e9d020e3aea5ebc0e101b601b204bc097136d2d565af89208be71f9c2c384fb0c12180c24c846f0985025e04b8ecd16aa28942ce83450fce17cc28e8bd7185b3f2c50b4bd78af6243e3d587af104b35cc137838f023604842a88605092a130a2f9ca210fce16743c782b7068a3f247e58bd70be62234443888f15d622f45a18f791432285c61685b70b722874551819b0cfe23542648a15121e1ff445f8003104a0384305843f010a287c29f8519083e154c2ff87ab0dc6130a616c7e716620d142ce8fc91f962f5c2f9888716863de4447884d16be1e3c2f38a19142e287c2db85b90df220846c7885f1d06132450a8067185a3f1c27145f39f961f9c50c85b70b7217cc74c8a15056e1e3c50e819b0cfe3f0416a884115463d040338061012a3de4741898b1a7e27a22f9c7e71d322854598878f143e1be42f98e831c2227a47548d8e8be70adc2f94fcb8b6628627e4c57b0c061eac3d7812104de0e3a68fc78f15463d0468f4edf9dbe2a8a7e3c10d02c13d960338f0e906320c42df4edf9e6e22fa5aac0971d9a28943c78a211dbe14a4291851d1336285450b831d00ce1a2c631898b0f821ef47e386ff143a3d041f88b551f81318e0098067063a0adc473884b1116237427280bb05aa318c75e83ed0796021c7b24fc78f7a1bdc37c8a1f0dba3a5435a8fc387b612742104edf8fce1e3c1a28edf143a066c7e18e831c1e27a44c583111116355c1b68fc59bc216343d74fc394423b7c50e819b0fce1e3c15b8345063a3f0c4c5888b1aae0b541b680671daa28527e1c31d0cfe066c3f387bd00263f0c50a806707e20b544468aeb101e3ba4399820c9f87161c76a87ab1ae62aac09086030c1212642614edf8fce185c7e1878f1dbe1df27e1c7e70c2e3f0c4c5888b056e1df47418edb1f8a285c26485f314293f165f58c509f871e3c3de8e9f0ef92d661f88b5896ab2d542724097936e3b3404b8a249f83066c15b8ebd1dfe0b5455c8061121e3cdc7dfcaeb10b13de63c783a11ea31c043df4b898de22e2278bc8d1111d38ee1f68430904b0adc03080e1104934162c387ae980b150429b80e101b615745594371856e0dc47a8490f87e61b0c77445f39c76231a04bceeb012e28842f98a230f1e179c344895912ce25b44b28b4f174622944a9893b16863af46028b9d0f7e1c046828a170992285477f890f0b7238262688a18921f2084551890f0b7e2ae41f6855d09c1341615b878f0b7a16cc5518a190af6132c50a8eff10522ae41b683ed1f26139450e80611e2d30162ce83990f7638444cd8c05142e147c04f851909aa134c203830d001e06fc0f18d04980b16cc6028a9b9dae28622f9ca211dd6288c3c785e70d1225644b3896d12ca25bc5d18953119e2d0c4268ebd18c617cc5ce87bf0e0213fc50b84c91ef228522f9c6890f1e004c2f98e08812f3bac3c785e7068a28845118959012e25944cd8be916861f043de8e0f07321bdc37c8a1f1536101c2808a17013e10746c68fbd89aa003a54dc6630cb207940f186ab0dba1adc49282490c76009c1308a9b1f26161c1fe40978f1e25644b3896d12ca25bc4078be9168621343e08e0d0f7a0e8c1d086ff1e822084422885f012d3e2622484c29ef3019c61681351042217c0b045f39226123421a44ff98c6004c75e878f0b7a16ec70487bf0e022084551885f0be6058425a84ff017938263dd8e9d096a1cd42318ef2812f2e8c344831f056e004c6318161017a025c704819111fa06041044d058ca2287a602c5bb17463bfc6828c049eef1a245104f678d2a1e0a68fc7010542347a7afcf571eb2206c2b686c70f2d3d662b783770f350fd61fa88c3103d3d5e1ba8f398d921e62662cbc10d82331458c4e81904e20ac44088691e723a0279fc2590f313ce6153825506ea1e6268fcd1f0f7d3cce34886369e57071471941c18c2607043264f1387ae11a41ff4ecd9d9a2742785c41308613bb608084309dc712dc23187349d9b08045134ead88161402738c279041508061008a1a9b9b061411b4daf8ae215cc74e868b179911fe0cd8f571e6d10f6411887f06e60adc23f440986e61e3c44388911686260c3de8cf10f321bfc2b885730d923a7213dc3a107460dcc15b831d0be6373459082d31e8215d440f819100b212bc3ff8409087908064db820106e61e3c15b827b1b5e3e2450a856919e225dc4518b4306aa1f045ce87bf02763922725c97716861efc724c2b712ee228c1a982810062208443f88571eb1387e1fe863a97972f2c6784daf86e61e3c15b83a3074228542b48cf112fa25dc4c088e711162d0c48e88c709c6392c2d185a9189b3c2c50c48c7863a3132454c3cb09c1210e5e582d288ff2c8473888a884f708043c9827b08fe1fc479f878f118e210c7c48f969b431a6c50e48438f1e0adc1d183a11c22266c29383330f06199434d8695143a287c3058d3d104e210c6cac8dd12f934f638184111a7a2f3a463c78f063a231c7c487c113122dfc7bb48c78f1e0adc18e8f7907460e842658a190ab2231c6784ccf800200fc7b58236982f07ec39d4bcd85461b2439b4ba98cca1e0a4a0c559120733c466885ee918f25f44bb8981111622f45a1891d1d7a3d9a42dc701046e) (ReplayFast.packedGroup 6 0x1e0a0c8c1c106e61e3c15b81fb032207040ff888703f907fe678855f1ea907f60e08cf10ae61e3c4af857106e61e6435f855f056e2c840c78ed10f1e04ec1aa88ab13223c6c3df41fb8f1e00b401785b71e9d07061b9878f056e179c0e081fb032325f44bb888b11462d0c5908ebd06a60d547bc819102762c9a0fdc78f1fa622220e0c78f0b6e2e745fd888882fb16ec2468483133e1a2c00988c71e2e10d208ac78f133a28a42d9868b002621244be897f12ee212c44588cd12a62d0c27f401b80ba28840be837303fe25f444589771686228c4bf8953130207f41d0878f03f61b1c36481c1040616dc7a08e9d10f201a400d80db0229080e0fe81ff12fa25fc4a9897711462d0c0fd86c90d8e222c3dd8c4d0b760f1c60b41c18f76157c0e08dae83f70dcc44588e70f761e3c10189131e8236bc1f3868b1b3a2f340fd837115710f9e22d84e0878f0e8c1d082b706e61eec6d78f4111ce1e3c46e83c71b5e1a2c5e68fd0878f007c7b541fd8f760e841b9878f056e07fc4be897f12ee222c4a988a316863bfc59082d31d7a064403083c707ce07f43638e9d0b6e10f21f3c8e707420e8c3c7891307cd0f1e4458ebd1dfe157c75d41ff99e23f342af81c18b7631320bec05d142a132c50c85b31d3101761b9878f056e017429485230a3a07040be87c1131626244458beb16fe229467887991eae0d4c1aa86c7020e201c42b81ff063a26744cf855f1ef507fe15b8373020e208c43f881f16420b4c0c8803f046e00ac7b087ff0abe3ab4514417d82fa0c744ce8e7d133d05f615b837302fa25f44bb888b1686285446388f3133d05f63c783730f321b1c7ab8cf112be05f40ff8cf10abe1cca103c84f11f107fe3c7899d103e3a74345801311861bfc25787bd169a0f1a0e0c3730f1e0adc4d48a3314860c74463806718c6004c4468887111e22fc4be898b101e2fa45af87c11c1a1ef428084e507460e84322848f08523a0202ec3730f1e0adc510805d0f82262c4c488e7111624e45bf88a519e21e647ab835306aa1afc36386c1020e201c4118ab9103607fc42b887f0382157c103827b046e00ac380827d11ba03940018061106a19cc3288d1f084e139213dc18511b9081e016802f199e03920e0c107103624e43c782b70bce10ec2ba86730df2070420441ff91160adc1b982d3164206440c7810710e2201c411883d10fe08dc01582a104fa3d842af8bd703fe199477c41ff8c6e287202eca2103fe01743c7897716861ef437f82b706e625f4445892f07420e8c5518207033619fc360847f0c4d081e0ff878f12ee2d0c3de86f9087609ea02ec78f12ee2d0c3de86ff0df209ec18e83a1073e0e8c1b9843b0d8225f4497867f0336189c3068ee911160adc16b8977117a228c4bf89531546017441c88d50bd62f5c2308f9080bb24bc33f819b0c4e183c774888b056e0b5c4388aa310563cdc434805d03a23db4151873d085e081a0ffc27b061e0e841b9878f056e33c43cc8f570d8e1b040ff85651f8e208c40d86ff10fe1ef45d4843b1316262449c88a5038208dc1ac840981c21fdc30888dc83ff1e3c1b987990d821b1c7ab8cf104f60e841d181ff0ae63f2420488071046215c43f878f0dfe1ef44c68953131222944c58939061e0adc5d4843b038208dc1ac80e500c20b5c0fa81fb0ca2120439d41ff861e1e3c15b85e70aea04440838ba908761be43de898b1312222c49c88a505ae07041ac81ff164d10ee187843a83ff07ec0fa81ff061e1e3c37f87bd1316263449c89530e761204328843b9db61e0a13dc3a107460dcc3c782b704f625f44bb888b114622f45a18b2105a63af43de81910dfe2a8c43c823706b2040c01f8ab91dee1fec2b1843a84f71e3c1b987990d8e33c47ab83a1056e179c0be8e9d100e208c37f883d10fe1ef44c58989131a222c4528b2105a610f40c88b350abe09ec036473386e633c43c787991eae05f436383a11f92102437f843d1c9a1ef20bec3a107461e3c15b8dcb020e2234443880f11462d0c1ac87bd0dfe1ccc3978b27032205f4102482f812e216c69f42359c960dcc3c782b719e21e647ab85730ae21b04403881f1572215c5518f79131626245f588dd114a0d4c1aa823501ca3e040018505082620ba7e9c5b90b6e0dcc3c782b719e23d5c29a85630aca0d5455c88ab154626447bc4ed186e61e3c15b8f4f1ec23b447bc4f5586e61e3c15b88a316860d547bc8b9d02763d5260bce9d06e207fc60b4fd19e863a727b5c853056e007422d84e700c23bdc072818506b1080e39a82030e713b06360873490b73b0442d8a229e8b12d439a485b86e61e3c15b831f12b2259c4b28b7f174622945a18cf10f323d5c1688f791b961b1c0c88f4506a6216c3df4f459b960adc1b9878f103610f443b85351e8934fe69f80969cfb23cc4c5898917d62dfc280840f1f9923ce204839f0f1e1ef437c86ff1ed63f34030897d1cfa23ca760c3730f1e29dc18f8e9795ee3a5c760896716fe2e8c67887991b963f3e23281099046042269fc78f1dd6288469f8a2312b225945a187c10f7a1bfc75e83730f1e25644b38b7f19e21e646e586c71d393f363c78cf11eae3f227b5cf4106e61e3c15b8f6b05ae06440cd8fc919e225f447388dd09ce0f2c30a4fc98ae615c474e4fc78ac6159474e4fc192ee22f429b4ebb8ae2))) (q (q (ReplayFast.packedGroup 6 0x1d143e95019852e07a280bc2490d79405616088fc910b21a44425013890212ea808c3e31565403e2ce8bf698b7056462d500d870a0ba2805c5530bfd40262af90078f121e6a802c7e51759400e2af84e2a0031fac5d64fff80c201227fec86303413fee246864a9ff30a4435b4ff785360f0a7fac24507660daa7bec5bb1ef93fce0ac80ce9fe3327c6284fef828a02b27f6c6990f053fae1f587fe9fd31f045ce88309fcf09141b54fe58b3e326a7f1c6a106793f863c0877d0d3e0cf264ccc570b6632622f6c0670bd93f7e42187989fbb079c3314fdb874e0bdc09f87c09fb31b2c77484610f2d3f5e01f80e29e730de479c4fd58ede3f4e64f85049fa3168c3c687c11f9b14ec1cc8fc981ae0d92458c37f100e22c27dfc60b194d23ae1f888ea9f2315c43cb4f7f905215d27bdc3151efd3db644e82f8998b331444d4f538b563d4a7b5c0910a053d8640388b106f93d7e3c58f5e9eab019c27f4f4f917e2592578caf11c65373e3c783a31b9d061619081849e371f743e74f1788b611742704ef78226043c2714ed18dfe16b43de41158b76045275dc59f19753a5e69587989d030e946e987be9cfb091435b4e4d96fe39343cb4e7589be0b52726cb4f11fa18742704e4b8d06066c643cc870ed939262e78afc99f302140ac80cc853f182c0e28e33112a2264496880f119e24ec312820b086e193435f829f095633e26fdc60d0c1e1fda2f6c19b0bda0b526d7c22b045e0a2c1594cad86da32b269fc5211a3f0cec3c04207840e02ea688c6050eea1802672c65f0e42079a667c921198b23dc6324c9380ce324c64d4c6381aa034461fc14502d9305e36b86b498130fcc1f58ab297af1c943e845fb82e205ac2fd81470fa52ea637086df00512d660e2861105f2023c3ff4b4d86722cd603d82e4964f0db41744b1d8a0a2bde699864e95bb104c0098c65020210d2558c415082e2a924c8c38b071a00a24a7c7ad0f560e2c1c68b1c929b1eb43d5863702523022479c387071223ca49ac89d0ecd23ce6bd802908ee1eaa475c06711d61392461cadd112922a61b2826106d5222639a8b3f0ed921f60d9863690b724bc445862710971d9416845f38b0e1eac3d7826f0be600a423981498bfe18240a4816a8be7048409285f290930ec41b1483987e23efc3124835836620be37086df05c60b9c09280288ffb0654558473386f21b343cc46158c1e0ae447e45eb8f0e1b0430586670df21ccc3df87bd028217ac30a864b17ce339449b893908c224b45bf895116321e6439a811304ae206c48988268f630cb418247338df2199c30587870d82262c4c4898d125e24e45bf8953163218945e08cc50f2e1e6439b825708c209dc089881c8c2b1be4333860b0f0e1b0430a87bd1316263449789531bf6189230ac6150df2199c30587870d8225444a7894d125e2dfc5a18b190c4a1e5c3cc87bf04ae0fbc08985eb08772ae421d46158df2199c30587870d821cd439b84b5084e18944958aeb168625fc3df87970f3217ac21d811304a62ae22f5c6f90cce1b041418279178224d439b44ff86e6157c796447f8bb21c9c3eb443d8296029a21dc48d0853050455143e785ee0a0c17c43c78816141213dc059046b0aec16942038b6e2f3a0fec1fd06e60644396878f1dd63a5c51141fd83223b340fe8a25056e080c1b6823507ce14a44cd8067118e223c5af84e507c20fc450e86e70d3618d211ac203078e09ec1b687eb056e2eb47088a1f1d061df418e869b143a39d448f4203856e08d41f3852913360c740338203143a10260cd8b5884071fac10143e78fd60adc5d68e11143e3a0c3be831d00ce1a6c50e819b07e20b545a48efa878f148c50a437187f6340a13dc587142908d63f48c4b142907fe2d98a3e83fb064476681fd144607fc512831f06da2bdc50e87e9068a1b9c11a857b02520e3c130826b1dea1aec35b84a107ae30fa11ac6e718d107fe18f81ff15ee08d451241ff944a1e3c396839f07420dbc11a831f056e066c341876d12ce25b44b2892d1746203c16a80610ffa23f443388830c1e182c0ff4235943a1fa4101c6e70f5907f651181911d9a07f450a831f15ee06447668a250fd2161c3d586e7143907f61b68a1503fa28920ffc1d1054e08120fec7e91da907063f4857b0dae1ec20c8c01b136d06160338c5902fb21f416941158dfe103c688409782f6068202ec503193e1dba00dc0971d9a179c417805d1442006c0c285290a46147415b83730f1e045418e899d133e05f42de85b30469045615b83730f1e04540be819112fa25dc44588a31686231c1aa87bf133e04ec2d98e4883230dcc15b8cf103fe157c2b88573110e231c4cf85bd1da106160c8830f03820dcc3c78185033619fc360879912fa24bc78e418583220c3c0e083730f1e0adc0fe897d12ee239c4518b4306a60d547bc87bf173a04ec37c8e49154614d446e8185115218520fec191061e07041b9878f056e33c47ab8fd30ae215cc4038ab91036215c62685bd0b762a8c3808f791316262449c88dd114a0d4c1aa827b04fa039400188350ce607ee209865083830dcc3c782b70bce07ec4c48f790f7e2e740e0819b0cfe1b043cc897d12ee24bc44588a30c4e0b5c1a98355030a183409d803f154907ee1b9878f056e2dfc4528cf10f323d5c7e983550d8e041c2ba41c19d3e) (ReplayFast.packedGroup 6 0x22f43e087bd0a6e0a1c24588d2a327113c210519187e2104c3358be6a31f273c15e89cca31b167c2f7518b9b2a1e5a8c4ca09033626d28c3c1510775461650686c11411460e02880f6a30319f468dc3f11a3545fe3cb87891431371e6e38a2d0abe292a767c5ab1d9d45f60ec8304a2f70cc41b5818b03d12f5e1db8bd6a2f317645c7489b8cce104c1f884b91dda314205cc2b50116019c1898ae9112a226c5a7884d11ee138c2a980b89187230c574517782a22c428bac7e10f9d45ce14c8038a1c3371c3cb4c058f2230120fec2c703f9006e0f8801a8bdb0c742f641918f6e0642100c2c70401324e26490e08b2f0ad464945938b2600942cb4f318f0e3cc2459c37b116507f60f881fc80371edc00d512b8cfa44aa204c685081117b634285ec89ff0adc27f4191858e06427b8c78b1ee108063db82009eab0adc7aa4e4b863e392a649c313192538de1a28e369b1f1e3c6c74f598f163d621b8c6e906e13d5e3c58f5689271e442494e13894e384a89fc78b227d3a963368ea4a1231c5c84842038f1a080a706c78f1c1936463c78d90a2e31c743314dcd849e3732747c2911d1d442624e9108a0e70624839443d80a210f28b7c71d0d6d414e0289052a2db06dc31d516b909e23b28b4c39f1c65459e00481ad1acd45960f3865ea2c70f6426483fca2c31044551515f8b4615642f7515d80b20b52882d0a52209456e600852ca2b324941b1515787be11428aac3b10609454e1c28f92a2a3027c195830890e7004c4398cbe859f1bf4167514f9ace436c00490b8a29b249435b514b8ad22d9c6a55149957210a27efc78b06e63f7a8a3c06706260b4a8a2c69f1ed9450e03d9141866a0b9a89fc3730f3144f62108b0a9edb149c19d8782927f3db449f513b8622066c7748b491aad44e60c481b8a26f091c35b4e9786da3a5a89ac07b05d144ce5a784e0a2630754182512f8012061c6b3512d856a0be2895c3f10ad2432a894c60f02ea189a854d0a90e11449e02b836d05c914c627d84c90a6144963828e070506444a891c463116121b617c886d041137d615a8df4a24332d43e1511f99b61efa88ec5691a95446e3bc8306a233149c7b3511797460b6288ac3f31a2d444e305864ca22306f40c6510f860a44360c381b8a2171b1440d41bb845e08b40c381baa2130f6c2115107a1921402882c7010e75440e2d98c50a20315942b18ab8a1ff1f0409e85028e5f1e1c4718b4f11ce2d0c4b3897d0f7a1dac3978d4aa1fb15cc3cd482d8ae220b287dc3330f0543e631a863b043e1aa287bc5370f2e10e487ac6bf0d6943ce348877ea1e31a5461350ef8786062c1b550ed8e020e947034f4989223d225cbcbe916862e5a875c1ad05d143a63828e06a1cf262c4c488e716fe43042704c1987c23062872cbc92005438e2af84e0a1c3135403f82e88907120c2488734952f1a4c54b50df8d020fc486950dd84b21b4286dc2e70096359a86cc15b0be1435e3ee87aea1ab0c3410b8306a1a71dac57c8628a1a31b5c6344ff19fe21daa865c6c121961892867cbe918a143362b48930a1972bac4bf87969cf339e481750c9880e309a7c6c2b91f19431e1d287010f8543165f48f7ca187108432c50c187c230643cb41cd806221ac0e6508f8d26423a85fc6a1217b0cc43bf50bb870a0d8a85cc30920320c1a85bc00b00fd42d612386baa15b0b9c1718125215942ce17190b187020e0c01450af85ce0b8c31b8639024a11dc856c26f005142ae3438a6ea15320244a550a7848a0d8c14d86b6a14b09e47a850a38d322d2a850c7970f361b1c1bb881aa13f11e40948028a13b045c07c509ba12e16346bc8ba121330e1c3d64e478a8214dc09c81071c8d425e3d787ab07122e8284acaab071a1eba849c92f1116212c31450918d2e076e0ed865a98db1b2c63648b386e60de41d488b3103512b676585ef0be212b40858abaa11f1a5c37a508d8c3e212a835c053130d3efe15a8fbe896f12dc2b3906aa1170c141848151015102060278080a113421c17a82f7038a022c4d3508794823cac50147f987e21fe2842c2e7009e359a82ac19d20a9420e38e8658a10311dc1ff507f8f1a16cc3de507d88d2114283dc267056541e608d80f6a0ef098435d5075973e2a32839c25f049141c608e80f8a0df0c5415a8d7d9afa1db2214c483085141b617282e9066e06e2835c5a90bdd41a63ee87aa8ffb0fcc1f587fc8327182c833819318b641a2491c505091a140a0c9cb191246064a834cecf1546081412a8ab898b7070c792864c8173140c62d80b8a0cf06640c9c193156541960ca82b905a9418e60684e4a0c3019c827505f814a0c1a82ec6a116452f2e5e58b20a0b71c8473e50598fb61f4282bc0131de6404c21950558e660de45ba5053829602a23a1c7430c09414634b8bbea09f1a141f88b5b0811413637b8c06a097104c824c59f0a01411e042830ca08b19b4209904387e23e7a820c5b90f8140fe052830ca07b070c45b406386f6018c16c503b8b762f3a81ccbeb1e6910260cd84090eca2c6a81bc3e50c1a18a281ac5b30a0540ce40b8014a06302141cc8306a05f1e342d987c0a05b1f6c3e9502b8b3e140a814c56909c1409e341876aa04b1844811c6130ffd408625386b4a03f1c8c2ea87d6826b04cc09a87c0a03b0a341594ff983d20a647fc501b8fae)) (q (ReplayFast.packedGroup 6 0x16a452f52d5983e1f02969c1d503194b462d48a58a59f15a452c52cd85c60ba419a807ea59700341fe92c988d242d2963c797258b2854961c56914354b0623783fca57f11742ba52bd81da04941b452bb8052112470a52b98d6e1b646f191b7a16246da95bc15102960daa95ac29707854ace0a5805101594ac6539855f149d2346209843111a22482599c0d51b7a00621cec6691666444a1cdc39b073a2a8a957c6c119114ab61c586ef0f594aae2bf8f0ca5531d6c3aa828904ba1a741584c4389a2135408e8c4301f611e423590b4a54f1a748f652a5858a22fa951c6590cc61a4c0f352a18d264a7e0d38b129833254c4678735183210c245cc81900290eae0a08483006222e41d550f796fe23ec87b529d8d26196a72ac0db1ca94a6e14b81e6a5331f6c37646d392861b4a94bc3b90ba21f5a943d2970a2f176494c87cb0f8e38bc0f2830d250e145c70c5299a52e17642ed871d1acb35943e8529789aa4a5c3eb92511b1a4a5294bc3b7077249b494ac4d3001d3aa61b9913f1d520d52949c85101c5416638d9058a5230ee401c528f865e4a22946c5cf1e354a2e3408772a5130ee404d830a89ff019c4ff84ff144949460529250a50f40fc8e592512502003a81fc3b9207d4a1620f9283875a0ebc01c5281883a198a93fc28d0eb549f62538155160d49ee38a8717007149e63ae875504d20ac293bc863103d49d66c6927389a63ef2938c44f23c549be1948d92a4db078c01c87271c0149ae090816aa4d30ca492452678bb24982932c6891385404e2199013086d498e116822b04ca0aca930c7230fad497e09081290986180292ecd6700fe496e01181b8a4b32dfc6d64b2f8646004c5975257892e108292ac1ad05cd494e0f283b706094946393872900713c5e1d887d68b2f2b8c65f85970ad215ac2b3819d116138ee78b8e3a9fa73f4c3b5524b9ade1f4438c80388f531ea4925524f80ee0b92926c38517a2492e1728077174149260ee8308a48f157c29f4d0b912e23743088d0aa48b1af44938e8ea487136400752418d4a30026efc3871bbd435e2c390d6a47f1f746ec523d865242b218dc99b063627a291dd08b03aa003a376cc4b0dda48e63d687ab0b1e2642472c55507e223948c65237876e471291ac35b06ae0b0c162837706ea2aca919c6df0d223a5432d80d903161af2918c4690d7548be0d282e2a2031ebc3d586ed8dda26426e0c65b1b82197a7e3c79112ce25945bf8b431ef244047e386ff0b6e1ef27e3c3a31eae1e447e38827214144064b28b431ef2259c5bf8f570f221f045ce85b9104e2a8c88090a0a45b090c01c522b83520e2c17452298842198a913c7290fa148960f181d50d513876912838b071a3872912c2e9243e13c45c487b2a4471d4c301522186d2053407c521f80fa0ba290ec63b07f613bc90dcac90f6548663d787ab07122e2270ec0291712387290bcb0d0d6e2b2c137846d0de9484e3ed921318960e1c6bd5215848e003a909c7db212d332e1718ccb05d1426e3f4909aa423091c0c6520f8f7e2e74469520d81f200a40a6838704760d8a905c70f0e2200e2904c70f00712cf629989631679481e90389c10cee2992903c6690d06270a902ca6b0d062722901c25b1ec141c61b48363029a41c2900cf4f0edd47fe334819d1632096c16851fd8c1619a431251fb8dae1ae28fcc121166947de00b8224a3eb0dac8f9c11b01f147c613682e8a3df175c01c51ed836621f431c8477215947ae58f8aad239a1d9417c51e98c06181c23884c2a3cf172c6ec87cf076a2c4428c84d5014d45de5b2902e9bcf09ac09483949b332aac35b4c5b87120e1c1af8029159a11242a847438e821d0a499c3090cbe45dc32d48ad9b321cd2409c1551bcd18a618881c50cda182c0cd8629125624cc58f8aad10262244889864f05ea0be462d820505a20b54247813d04a6043c41388ac9ddb3bb428245858b0a162401451e58f8632d488951218df244845e051e195a2476e8ed8a810f12295a8edc7870f1a29528e9ca790f0e29ea107d09523ae478435f86dd0dae1ea455586e5023a049c8ed91d306ca0da4174830f0d5e0a4c123818f037241b41948335041e087c8f28a1d23d2479c53d878d14a147a6529878d14fd479e3b08c878cf6321a8f2c3990dae1b7435f83b50072479432d8a82a3cb1d848bc91e50c4e28728f2caeb12da24ac55687630ee227e45228ae91355476e8ed89fea3c71aec35a8295049147868ed87ad070a27fa8efc70d1c2947761498248a3b742548eb8ba4a3b328343c88a50a3af16042c191d59322378284ad0950f55474e1c28de10f5e049c17251d1927a23dc8e7c5a918a147360e286790c9d036624e83db08a1017e34c865a80932ae43fd805f01b201228e5c0a3061947260d38e1aa38f002c05451c58e521f5a728c6691ca1460e0a59182a387180c3a78600a383182c62a51bf85360a4c35b51bd8d1e196a8ddc55f1a9546e634083f1086146de0768368a36b08fc35b51b3877235927ebc53f0a6e04ec7eb51b18b9e46be38c87cea35b1afc2558754a35715a48d4c5a91949469e24a8de4a34b26245544d0f873e0af468751a3873e0af417e51a1898617fa66cc78719b1467e2f589dea33b0974158519b808e038a8ccc1e50cb5465e47e89890f8908de13583628307060c11b51959686) (ReplayFast.packedGroup 6 0x17a46ed92c514494ee653c856914b94e2e9c58a72a76f009498093b585d20b8c19c807e9bb71f846ed53b3978e1e6a9d4c4230a314d065e393728bd34d042f45373a6d61e6a68eca73148e29e468e8a60a6d74c944ff4f2b9a2e28522f4ca2326e64cd4349868f0bd23cac81086650f664dac1fd899127514dae98b936b0d6a1bdc513876b12ca2d0c9cfcd8f13fd4dce99a85e91e564dcc34e939ea75b1e3c27a53738f561ecc35487e91aba11a49b953a9944e4e9e4ff939783222742060c30501820c3259ccb391de54da66708a06a6cf28340c889de80a30144007531b9422281c2b48a00a5b7054c96d52d7a5ae29fa96dc14b0aa13cae2658f2aa59b4aa435b4f2ba66a4b3434e868f0bd218c41f08665262e0ff498d86b50d76357423780090dee1c3c91693b109a24b6c7958ecd27524da2966c665266a17a49b393ad274e37e426583e1262e0ff49cb846f0fda4ec45118a8925994ec62e38551028618129d6d3ad274d4ebe916818ca75b4084265936b9bf24c5c98d93970d7636349b581530aa14ea650385a914054e9e2f4939f899603da9cdc32905c503de98b83fd26361ad435d9389004a002407b80350e554d9e98084cb07f94b363b98967169e463e50a939b14492a461a9813901c917a62f48a9098fb290464d89a697ab00e49d1800e95234cd43189021203e2a4435a854b0fad2a469cf80388bd34cd48c7906909a2132c26c87b318fa18c430b902107c2199401985d7001e41ec3eb8da70dee0ff4354931708a635cc35d855103164dac5118a9112da25944a988cf17d2286c2f49141066a015c112906300222f5451945e9858e1e4c50b85e90da726a44fb92dd18c917a678585e9146234244ce45e98bd212e412a45e9a0c64e4c40385e9107a326c7b9806a84ab1cec12a87348bd34e4c68b85670bd200843698734a31f40849d385d726ce369c26584d109b21f5c37b918e920f0d644838354a31f4cd431890210cca0ff43549317004a4c0435d8551259a08c406b936b1446358c548896712da229449d93a9142229cc523918f27571d8456253a992ce22946b189ff0f16463a359c6b3047a1544074802896a312e4209902916a210c29b8c78b26e14d9e2eb93669e1727c44f684b91e150cfe19f80cc9e173c2c4fa53a7a042407c01c8725274b4db456853a383be0c329d0ca3118a228a29cfce1b15a14e760339062a73740a450d5399947a15a45145397a62e4e2401c5395a4ee067a9c9d0630222345a9c8c0391c32003a0bec17d0ed94c3e98789e6a71f0af44f4538d868224a29c5c56914b503de07b922d094e15429baca2f26ea28da9c4c6b5052a1aea9c3c1d303194e160d1818ca70700cc3955381941a33c44ef537f8d8244fa9bec9f30bd627da9bdca1f26f3287451293778bd628829baca330bd628c29b9c991264d4cd626584009e57009498082e9266a0b8c02b830f1e56283c8318a009e57363c7088f2b13154dc61b98358a6df012c007536da45a1ada9b2c23d0d7503c607480f126c94dae0a580f1061a062c00753699d9a283c5088a131c7e2f1c6984c7b944e285c50d92fb18f54d969b28028a6cf408480d53659e06003a977d2ef05d14d8e523936198a229ca8c7c359264a28926b1cd63231d4d7e1868305065641aa9aec305001e077c01c535b873e27aa9acccb50f894d5e508839f13f53fbe06a89471fde03429aac19b13c54d4e4f9831513b54d4611f86baa69f1e1c51252f593fa279415a92f49bef17543918df6a69b1c3435b534ba37e08fc9a4c6b70d761134395534782a200e29a2cacd070e3cea810c4d720414d0e0aa8038a04340849a0c4cb18794c469888a48a67f283c67889e097072e0c3b5533d86322aba99dcecd14254ce62be8028a66f280451c819113a54cd617482e3065601fa999c12702520ba2998c32905cd4cbe14d87cea65b0634007532b98161382994c32b05cd4c9e76689fea64b0dcc4e84f2b912e2e7c3b68a0f138e29c479589f8a4ff0a6c93f53238fe22eaa918cf93070e0e241ae923100514c8685882e8a63f288498ec6c114394c6e98b931b07f940868108ad0a637009c8f14ea9856e3aa298cc4c709514bde5078a7f25ee271a98bc46907ae0ff298aca0b0df22832989ca111502272400d89e2a10f27b484389baa623280c0c889d4a61f280c64d8998a61b00dc1dd5189a312273a985c9fd062a27925f3c41317cd4c261ea84209d8b25b47625307866a0b927eec6991fb94c165438a22a607104c65352ef809a4bba980c025004e0e52810c4cb20414bfe14b92fd84820632978c31b0ed9408681092f0a5f72f1c3c78a10a5f31f043df92e10df24b8a97bc01b13c138f671e876ca5eb272c53f89e5063e272c53a8a7f155e27f2978c00d08020ff4318846925e24bce0aa814d0aa14bc601c8baf05260632810c4cb20414bbe08c80f698df29246378a7497bb0adc5ee5021889a4082831d0630ed54b6606880d3023e020a810d2d9204200d400680090aa203dc01283fca59f4b3c51752ed8baa1542975ce3f0ee54b6e53f8a8114724b6c531522f866e48ba974c33705c54b9e5358a73139227ec4f18629856a18a2972ca81148e16a453052d1a5a228fa971ca5b0b522902970ca7b148616a452e52df8ad223ba96ec41314dd4b6e2b48d16a5b3113485a52d7948a))))) (q (q (q (ReplayFast.packedGroup 6 0x12343c39345106150262bd90d0a807112423d50fd86f643f29f3c1350be944e612f9138a69344742b48d411c42480c3cd53458b7a2a8c55c933f8ae63bdc3cd503d87e61b2c3124fcf82863dfe08b816a9dc348f4980939a867f0cfc513495b9efe3f3a19fd3ff12b61b7431d84d7067e35f60d39242867f4ffc4ad86dd0c7635f419f8ee09f9f06d45668f929dc31b7477093a71eff09ac36e81ad132211248f14ee18f663cec2bd87f2867f256c36e833e9afb256c9ff86e7067e35f431d81b5035a2b348f18f93089226426bec95b27fe1b9c31d93450f563cec1358acc92b7256c5134ac18ae615c440d4aaf8d7e1b24363863b1572069c0d880ff1582478a4adca23155e35f49ff895b065220d60d988350c75256e4ad86a89d7b0264007482f8c5e20ba74bc07705d538f6308864a9afb2abc74b92fb12b64ffc33285330d5206cc31d86bf099635f43b5896516863a846c74d7d9422282c50689e714021be47ce896712da25945bf895312762d0c5f4911d0e6a1efc3de90ed095e0e9c17988309a773fe4a0481df26912abe332876b1d2e256c3548aaf1a760bb40f892fb27fe19944b38b7f09a235f426b84d9001e069c31d86bf1b1744fc4e84d7d92ca2d0c5398a79148e1be481d940c9a7707c497d86650ed6283450586f905da25b44b2893b16861efc3de814109a2280c2098ac50b761944309828303992abe4ad8e970cca2abc6b192fb0ed638444b28b430f7e3cf47708aed92ce2dfc5cf8373227e1afc69d42f388260bcc6834aaf9d2e27fa4adce9727fe1b544ad8aaf1502284c34e86d527fe279415b83730c7629fc4e589e5063e19940c78d7c955f18ec0da8aae92b74ffc4ad86d50c7606d474b8aaf835a478c507c44f2485256e74b92fb0daa1a7439693ff0cca2abc4ad8a7c93c32024470940292b7278450782b706e6271c538861703fa34ec445893909a229142098aed12b6278450782b706e61efc328898903ea2dfc45282d7267e3dc46dd81111f9d2bb64458aed164134ee453898b06a61efc1188d3a955f3a5c36a869d27fe199497d853309a22abc76685e71c7a1dac4b3896516fe2e8c4528b431b1629cc4e189dd06e633c489f81fd063e3af423293e70f822e746e58f7e9b171dac4b28b4312ce22945bf82ed0a6640f44e489b113760dcc67882b72076503437b86b7046250141ac87bb1e82041c6c588531f015036209896d12764f9c562865107420e8ca05c613039940f63b5895b207950260c58ff8a80b0dcc15b8352a07b4f9c0fe89d09c7b4bec71e896516865012557ca11141626d44e78a03063e1db44b6896512762d0c5568aaf05da256c18f876d12ca2d0c81d8be912da24ec2098d071c0e34c4328813f20792abe81d8413139e0c7c6b189e7155e3f6c8e683a510562d663098b58a80f0c7c19189949ce3070c738540592b61efc55489b303fa27324adc6f712b5500e219843508b612eaa00c5bd0f894ffe31680f69d2f199419f8ba91446289c51280ed0d7e1e1c74b93caa7c742c49e5c4d909ae48541b453bb8aa21ac41b452f5a69e13d295ec5d5235d0cfe07b833f0c764af497a934509ae4f2c5668f93071200a422493baa79709ac9a593e31f254d1634e874522994bd69a287aaa57b2f440da8acc867f0cfc26b84d9266a11342a78ad1048e33d435b91bf0e552ff685a8247031a113435b82990e5526ae5fe87be867f03dc34e833f27fa4fdc73e803901e64af467a89aaa57b0e641d792f4935718ec1b3c92506ce06da19fc69d01ee19949e593fd27ee39f401c863b01e6063c49286bb27fe11240db802919ea4af426592b7075e051c19f89aaa7ff09ac1b453cb81ee4f2c9fec63b27f706b456853cb9cfa4fdc34e80f70cca13449e553f987321bdc9f353cb8ed618ec49286b70dee4f9c1cc93caa7cf25945a1896d12761efc703876127cd39f63888e7ca67315e499c4237846e06da9fbc44d0e1e1ad24fcc3790f350a9e4138881054d26ae5388a35138e27844fc89ab06220ad40e28872a7eb09ac1cb436784d60d9a9f9c035028a47a29f8c2610f594fbe7088a26867f006419f40cb9322032a9f6c4b914594fae4dc81c513d54fa63058ac4a7cf291c5628a72a7c74f8c9a853e581ea003a9f1c54911514f8650e93df8f2e4f763608a20a7b7262c9eccbeb27af285c6288a1ea793170c9e452ef93e215a44f55149a14a094c8a45079a0f24bba911d2230c0103de26b80f6a7ab274c0cd89b8a6c725945f4936283b3076414e53d393d24f4618c89b6a79f1264253875aa79b1f7c6b753cb807203cc1b553c98b8e00e29e3c3110026022c43653c58946129c33153c3a5fa078401c53b9847606329aad35513914b2e9dc8a3281ef136400784cb259603da065c2e901960b8a9e0c03903be4bf29dfd12515754ef607985c70aa14bf697e8038a777136499a53b78e1a4aea99ad0b5001d4b6e35a93890e554b1696d80a88bc300dc2f050218bd628222f4c1e5060903de26580f70801100e0c88a2681ef132c2f486910d36100c61e80f6880717a420190210d224cd2201c5e90fb2132c3d587ad08ea100c566826b1c3d408626584010cca0f8481085e91bb61a6c3188e1f09a213649db8b51258a4eea5a8ca11140e282c5008a0d16a2280a9ddd18f11d2239c467897d1a3a1e2c9b952c5a042) (q (ReplayFast.packedGroup 6 0x11ea3dac78f13fd11ee30587930e5a19943da847b0f1e28043b583f121be259c9c98d17125a34f462a447b8f6a199479586d701ee434423d8a150dae507c60f50d18cca3cac86847b58cca3cac3b5896712ca24b45a78be90f6a13449d047b58f6a286c332860b0f261cb486e447b889211ec3a987aa8f6b1b5c3f493f915921ed2795c57f1e554d261669062983f1dac4b28b430f822f3c305896713fe3d0460f934911f9502626b84d927e338ac0074f2b8aa63caa95dca23067e087450e84cb09a24aeca0492e2a57719943b5896d1276259c5a7892d0f261cb4305940925761ee450d93e9145243761f890df18aa398c9c990dca577182ca0486650ed6259c36b92bb0f561ecc47e87451aba1adc2248261283e00a41c493490b52280c15b89d4a693281c15b89d8a5771b5c56685451aba4fc435d4d3d88ca437260fc76b12ce24b430590df18aa096476c8e42983b1334007421d89960872274c66518390876511821d067e1cb43328c1f09d234f278fcf4f0ed534f65328a3114e627743c3876b12ce25b44b28b4f16fe233c5a1873321fa1ef43e08287105a206c4a28707091e12148dc44e98cca13a43b5896517d2314478f44e98e5a19943058d3d146e13a44f183f121be067495d94349a7b19943b5896712ca28545a787870c160fc486f89d1117e308e16684e4983f289419f8a1d143e308c97d82c7043a19943058d3d183e1dac4b3896512de2e7c5bf940d168624743e09349145a2804576941ca6931f04a068b7f125a182c62a86cd2692505c5034c1f98464bec10e866527f2509c01480ff183e182c69e87c1142a182c3b58967125a503462a86cd1d3a27faa13cc1f04964bec3058d3d0f8227fc50a876b12ce2dfca0694179d3a15cc1bb93b2a7f312fca0b4c23867e1cb43328c2314e629ac51b84e90c160fc486f876b04b2259c5a78ae725774e4c23286d09847509c611821d0cca1e1c3b5896516861ef43e086f70732506401292baa77f15b43658d4a843b087451151c1a226404e14187be98471b6ca154aed8d9a0dd46dd44e9984650ca202c81911be0054809421d8b3a0cfc3328aed0d7e1d2c3a686db1bc608742658a6b145e50e43b58a5912ce2dfc88e421d95da1b646f186db0e9a1d2c35f821d25f60cfc33284cb01fe167420294390ed6259c4968b7f09d250cc2d6c797227e4c6a274c76b12ce24b44b28b4312da24ec5bf93f909d236ec3cb83750b5a296c8e08a2c8b5b16b42d785690ada4efc5185439a67217fc302816909a214ba576caed067e2872576d43901ee19942658aed27f150fe15b88bea7f328dc539860b21be1dac4b3892d286609645a783f10e5a4fe45308e6327261b429fcca3714e6182c86f82590e5a4f2ca1a802908ca03fc3684aed8cca2bb43b5534582d200a2576c21d287249c497d942703e219944b3896d12ca2dfc49d8b43287e4d149fc931b09b225945a1896d1276259c5bf800f287604b457685ad1eb215a42b68a3113a64494413903d8e66206a576c96716fe14cc52d8a2d28820adc399903d15d94fe63cd8d4b04b64fe29a2d27101ee4f2c01484d901fe179c4b28b4312da24ec4b38665288613449a282b7117e511e3058a1ea68b2dfc5a7892d13ba274c9a289d4a88725945a1896d1276259c5bf85331402273c505800f0e665034892943b103640f40968b9d104d50fea1c821d284e50fc26c8665058e259c93881f12882510ca22c5691429510e3328f2aa8774fdca1d5441925a296c516800f0c1650341f8817318aa2c6c366819f10ca4e4c41144e992ce2dfc5008a072636282c86684e90f3549c6006927089d31b2c4b38b4f14020fc4274810f240550fe26c859d2672135c07b93cb00521344007943f0e8a1d1c2ff860502d214baa1fd3f7034a4db40b292230a5e01dc8a04f2b9e5650f61f88a14a68b0fc4305940d224a16ec86991fd04b24d12a1dc0390e224db2a1cc33f287228729fcc79b1a961b2ca1d85ad0b5e4fe46788377277e2772a1dca0719e227629fcc9cf27f2282aa1cd4270cca1dac4b6893b09ae199426c800f047a3c0c9c286f7037e444c50f5437802a10daa1ace43146d08762ce833f0cca087435f8de3099603b43b58967125a2dfca1a943314d550d635f8d4b1b76154c1b693baa86729cc8e08a36a86303b499c93bb285f0484302421d867e087450e542d889242d29fccdd7277d0876332821d0ed625945a184d709a24b948db86b70d761bdc2a78e0707320daa8dbc24724852ade1ce84490d750e768db8028843b287c07b93cb284e199410e839d0052135c26c80ed09a21dac007824719ea4fe435b439d847e2adc26c800f03463c0c0c686f7037e0754982839ca81f15149a8421d81ee08749e5c4bf281d08769e5821d044642caa15c381055e50aa9e5d0b1285600a407693caa85708fc0d78270a8531c0c20b864a86af06fc1824183925a22947528823157221fc551813b06ae060c1aa5427867e1a9aa12cecd1411508e240864aa8433b34503541f93221ecaa0ecf591d39506e14486b8a83342c41b2836301da504213ccf251c0e09e41418204a82f1b6407b940ea82b070c3829112a82711943125411847e00a2a07c6d9089215e423d540d96fe24b436591fd08c2352a81ec60b12ce24b481e8965168625b449d912516fe2d3c3dd81410c96) (ReplayFast.packedGroup 6 0x49048228a0114120fc45a85045943a0cdc3c58a15208a4f7e96593c787e2351c9ef524183061a92822ca1b0ad24f7c4be892f11ce2e6c2719021831e015c173500ba04228327f7c32d24824f1a0c1ca1f01e22fdc5138a250996060a7a3c07b0672149c7f7418381e21a6c0c18a1c85f73194045831705f623e20c1c0f1291213445fb92fb293627fc50a860b0fd62fdc33283f1142e060c6b1904511ba2344294897d0956402c9a041838c161fac350866508263d1ca4e9493030626daa4ec5291cb1526e4ff80f10d4252243f584d12922199450b860b0fd62fdc97d8413142a5254a4b89b31326333e15e8ccea93323dc490549787e2266c14f89e8a92b14a4601549197560cb429493c789b2135ca48914ea08b182c3508665082641141f88f47292622fc0c188e318c226c2822c9b913d64fac4e993d5278e26720c1c3f10c16199482288cb119224b45a78b1f17d231b431284e127d2505462885730f2a1eec0c15493932a264c15b819b117e24ac58d40838afa020a5aec3f105ca0b8c02b818f16b95246845948f830e003aa44d48909a2522c50d548d88262fbaa45ca152356285aa44cda101e10a7e009839f062e0a7a484cb4f1212138258ec97d1b750d5e1ab8b1ca6b74d6c500490992121392a43c85912762b12605cc0b09c551063789440921304444845485927219429b2cacd0a8a1b949b2544d80d25132078c0f114452b862a28ae112b9520e2b4918a83571bcc0d5863aa8f328544e88cbf13354c363d98b890c5e4c32998cb890f6618ec135838ea61b0464174527183664cc210bc035261903c607882170d511a8e16889d0842f085c35193ff0dba51e431d92711af9504e3569068a76f27ac4e68c57132d4d862309412a65b276c30589dca47b2b342a28926a3bf2b343d381af273537fe5d486ad0afa477a10bc0f1042e1aa2557c7231bfd085e512821d155e1a8c9ff94792672135c9b084d9042e1c9401c800f034e18ec5d486ad23bf03a42a8421789b2087455786a327fe51e499c84d726c219943eb839928d61afc317876b12ce25945bf8aad23be4a5c979800f0d6206340df8217105e362c6b1930505ea279a8efd46b0dbe2ebc8ef923d07760a4c99651df8ed6259c5bf946b0d7e477a9b0d3ff0cca00d401b8723089a51a426c85510d7e18bc83c93b6955f087435180f10d52132c332876b12ca2fa40f894830e4a1c8c2688aaf148e4d84539803913f6341c1dc808521a92abe9ff821d0e461c9407886a909ae19943b5896716fe1bdc557803922c235f431d51618d7e2ea4356879701d2154c2a84aaf955e04b401c4aaf8ec21e2c50d8a0b141a1dac25c896d12a624ec39d87350c96193413b8aaf22c14d865398a47082629e453084b9146e1dac7e9896d12ca0244045808f119e24ec5f48d1d086a4d841f180150b4e2a9c40b864f0c261fdaa41c21d01e2356aa40c037089a51f435e86b504921b7c00684c71bee1344212547f835a003aa3ec44d124d51ee5d4946aa8f306c477a46a381e21a8aa3bc29b252151d6226895ca8e7248c2e05471958e09841ca5463828e054406952cd8d8a32241288736a36f518c4fb4f03821e3d82570c44915c13aa63c58ea88ea7009423c8c9081e303c43a9821d0e1a1b5426b91b70d6d1d4e10e94710b8a03c4a39870d0daa1d4c78192cca8e751c43a587450a961ad2a38c21d203603c49ff946d043951be0a383baa8db1c3436a946aa80b1e2ca02546ba37e51a635b90730c751bbe56686ef2131519e3e691fb852647ec2a18be2a8cb1c6c3e840f181e2288aa31c2bd11f951861cc87d4a8bf0c7c4ab545b8762492aa2aca6518a228faa28ca0b18a2280aa1dca3127d228a29ebc3b70fa103c610e80f10e964f5c6b7870d15be1f3a9f8c3b327e14f5e07886d70d7e514433293b78ed628944b38b7f23bf362c4ff40f1899603c2781cb710baa13023a9c02523bd03c610e870d01e21a9c3a98b710baa175c01c82ad0eb637942608239004a4eda3a9c21d0e1a03c42e287ce81e30874332876b12ca2fa4078901b0b3a174c9eb40f18cca514410e87e30ed6259c5d18b4f28aa1f6c1c8875301ee1c34a2f940309ae2b44a1d8f0301e2051c1dc93b702564c146b1805728b628dc4e98a01264a0b4aa2fc70d28bd515610e870d28c21adc1229454a8c30ed4a1d8ad0a8bf151435a545189965142a2ec5f11435515e2e987cea8a3514410e94570cca28543b58967169e516ca2c84df231d516e27184e507e24b3c535545995ce2872a2bc7db067d515680f91ef2035477e22491dea8a701c40075451843a1c342e287e30f9d513e49d89530dfa444c13b8736a89b01843fe54438c16510aa25caab0b06512656587aea8872c643fe86249d47160456487ac9d231e3c751878f1d2151062c087aaa87309ac1338224a86b182c64451d78f664c1c03b8aaa867f475c84a421d867e0874351543395de0baaa17c6bf216950ae2f58a5ca84f12ac3004909804224242bb523b89ae136491d541d823e04841725417946617ac51b53f9948617ac5234de58eb6379435c52a5a54a1fda95dc6d92859445e0dc8189156d087610e8a26a1bb0a243ad50d18e9a50bc5d04f2b85260d92648cc910aa10bee44e82fa9a7b15fc5f14c1fa22e259a23dc819286d087651192bb043a0cfc50e8a1f0996))) (q (q (ReplayFast.packedGroup 6 0x440e087e70af632043d590d1104907062688b51002203c433281c10d42287c6b18be717fe28245368a59147e27cc3c794a497ff34ec5134be7941a29ec5378a670f1e182c67c41c18382287a5a8c0f101722d441988be709a228740788b51066246a450f86650c1634ec5248a3914c6104c1f884b91a363bb44648085163e2ffc6375369921228f28d4c0f116a21a845104be78fce13445f34cf994864b8496e8ca696a3287c26881c095e32d5427041c1817203c435287e515e207042bd90d10f552bc607880b90d4a1f94008942517c6154c99d8ecd140628048d48a06802302e407886651e162d449b48af1066e13446858a0b146229d45328a5b13ea29043c792e3073e0fc425c8bbb1316263c47388cd17d62474272843718fa3cd42fa8057002233e29b4cb5101e202e40c18a0d14de299c30584d126d12d465a88a1e9e171f9c2bd8c810f562644236847327621d4a685d3df067e1f9c6858a0914da4b4451f878f1a25342e51386f91e16280c6858a069e171be4305878f1b1e262c49c943b119a0fc478582bd11b94f7e0c18a0d14ce182c9b4c18314f61e3c8db8a4311e2314497091e58fce0cfa5f3d49d24752d465f38af109a22d4450e51758f1e52325a8c0b901e20cfc8ef83370cca45d45a851d18b52226a5a8c60b067e1f9c5248a3914c60fc420984b91dda2d740428991071a2d445c55175867e1f9c69d4d9da806507a69dc6f9142e286c685d1d127d12f9e57884d101e20cdc05c818314ce182c07880b9030628cc3328a4325ba2d741ab8991071a16045a8c44925e63242578c0f10172060c35248c7944e287450b89e9136e3a8470885a9038a4792257c33f0306136426b8d3b001e1b8c55587a5215a0b940c380772115060e3f292ad159a440205cca1f099603c45a88be709a21a7c2578665118e376c3f083990f9e1bdc6ce80b91422272452389e313f6104c18881c515e2194205cc18301e22d445f384af118e367407884d11bb61f843e7829b0dee1a7c9ff86650e4602e401c8d0b028e14a48f440b98d3e376c3f087cf0e46274414d8399077637fc0a3863b23d2063c49285290d76112426186050aa628548ba89bb136602e44c9517597963c1e188831d132d36763f09356918f28940c180f116a22f9c6ce84af1ac61a7c51089d113fe0dcc3c584d101e2286c50a856919e225f44c088e711162fac49c891d097217dc0ac89b7118e266c00c86651e0e1ddc3ba8aef01a93c1e3e786f726d227a26ceca2513fe03c45a8869f136e03c40c184af16a22f9c26889d106e61e2c51093ff0cca4d5c9ef877722ea1bdc39287c90e460c1c01c812d0142135c845800f030e18ec35f8ba922c2367407f897f14360a8c4a98f06a7bf03c419991750e4a1f243918f5b9eb60c1a8bac7d7290246ca5f3c183095e03c45a889d113fe1a7c2014b5189961344a5780f1030619942998b5114f229ac51b8a47059e179ca514b51943a52bc07884af030619949ef86c1296a280c50083f116a245d45f354b5a96a28529efca33296e4f7c8bac6f722e907ce3c593250d82182c6c58d9d12fa24bc49c88dd1736193415b81f3136152e61dc83b7157952de3058a0d1486277c3c593e9056e3d32a5ac6c11b1625f44978c52a7bf28343c593dea6cf4d9c989900b296a289a9b3d36714f552ce53c8a6b148e52cc48454b58bd606444ed54b394f21be454054b194ce1be45365489a91229ea9c1c035270552be0c194ad944a52ae5109489143952a623c86f4895f132c2575487836a3bd203ac075001d4d5e3e98d858f9e2f5c68ec723252112be5128d85095e03c468e93ff26ae376c3f087cf0e4a135c1dd8dff290d529e20981c505f54d5e25781831a3a4d5c37b93ff1442199450a89ff294e286a9abc0f10f9e1ddc9ab54a789ae1e2c25c8569115a1afca43d4a90c754da650b841311de521c2d386110a0a2bd43285357a7fe1f5c417946a9b0b03c4a4d8d1c9a67125423384c2895f03c468e869f27fe060c332949b09a212bc9fe8a79148e272454089fb17521be420981c526ae194417d91d1135a2ccc53044af830634749b48a2701e21a7ca4d93ff27fa2ea459994a70d7e2f1c37c8b330d3e19942578d0b940626d44f38999082607146328d330ca112be37c8b330d3e19944f4839f057a361455484af1316285c4db899b062e342aa53ca0d1486271496e89f7135207141cf82fa96670ce4294807702d22cca9b4cd1d0306289c078949b178e529c37c93ff0cca4ff435f94ab26d2280aa55d49b142e3844a468a1aa95306b492154a7941a290c4fb8a5d294b0e7ca46549ba7fe0cb441793fca4834dbc4944d1d89a2060c07886650a6634742f3924114f229ac51b8a472936528e3f087cf0dee2422a4dca6b030629e42f386650a662a0437c890987e24fa45f389370d8a1b0c4845241943a347407881830cca182c92083372936376c3f08b170f9e1bdc39287232522527c50a94a18d820fc45f38a16a93f283452192dd135227dc3c58c65236e23c2a4dd489030628821abcb8b010a0d5a456c8ad0f2d402e8058a12a9272884a44c5eb144d34ee69d8b250f620544822d1bf078134760c18665208a29ac51b82cf94c2291c3058a7907e2104c25c889b1a3a354c2d385ab119623244968b1f163618949f48259059d41160c180f10cca) (ReplayFast.packedGroup 6 0x43ec2688d510fa60a6c1dd814d1a36154c2c085830af62aac4a68a21142a287c50e90d1143543ee67f80aa9dcf5104373894c9b5736ac51440ab89a202aa708c6790ce2271217dca31145228e44ce89eb26b626e49f5841305f531260d9939a983306b485748c380ce0c4c46140ab815628920d8c1b1268103c629490bc815702ac0088c1901e20cb46c28e5281e327fc00880f1015630646248ee7143e288450b89e9144e3a84554898b127234e44db8673038a07ea69cc33723d9347650f8a1713d2266ca5389b6989300443f08ccf1a7130664ff8d1d002202ac6248d85183227445138191066248ea6c2c52921f5312660c8d1d13fe2f1c2999325143e288450a89e913a2289c7508e111b1e31244c589890ae615c45bf88a51e7244fc40d885110ee361268ec0ab01e2376c3f087cf0536347469c4f7f8c0a3dfc2a84d3980221f846ed87cf05360eec6ff86350c6e4c5c69c4c19815603c400887eb183242fc9a0c6d50c6a18dc98b8fb09833004460c50bd86761e1260cc7eb0efe1df429481b1067902ae5128a1f015642f460c8a072636280c5098a0d0b5223ba60cca1b002203c40558c19217a1fc46679367142942f660c80f11dcf0044759c6d50c6a18dc98b81b5035a478a60cc0ab00223acc7668c190fe242f40558eb301e2004450a93671435306605580f100223062759ca072636280c50993410b5225f45f59450983327fc76681b18daa18d431b93170362069c8f140ab81e2004405584d909ae51fc58940ab93fe286c00880f10156505c50a85691dce02bc3c5856926e6260448e897d17d6239c4bf82ed0022285c2b4902907c218d435f8ba901fe3acc2098c1918a13ace81485690f16277c96e82b715b231441f18505290616ac04986131d653b9e00880f1142a14b43c1830f1dce2742a0bcd4f0fbe39b6743852c815702ac4ff4add9a9e1f7c8ad40ab942a2fdc0558a1b015e285c2b4878b144227a420988ef097219c415e85a70b562b7448c897d0bee1e5c7ac8f5702be1b1c7364add91ce2fac49c88dd09c614143088613007a2bd43fd86510dfa2a8a055ca1b002202ac2968b4b17ee288450b899b13d226dc25c867115b902ae4ff8a1501e2004405580af17ee505c50d4ee78f163b9aa0bca170f1615a49b9897d11ce260448e897f20520f8431a8ba901fe288465d8413183312e433885a70b5617dc60c86fd19f502ae50a80f10a5a02ac7f053df835a2c4a9c4d31726d34e2469c5367978e402e2b48a1713d2289c8738c0e9e0f285450d8bc70ad21b5431a83e11e0d3b9e5e58f07031e3b9a783cd4726e522ae10b87d68157004426c84d7015622ac1cc899b0fae407c3928039001e3c1c31b8ba90d5a03a42a8812302ad3c1e6b1818f034e274450d856916ae3c1c4db48ab8f164c9404084d91156358c1c8835306aa08c406b900b0fae407c39280391ac622ac3c5932506aa035c055801102ae05c409185510d5a18d41f08a1b0ad240a45e49372a0171f2435e86b70a8a2ea44c1c12b028e05ba455c78b1156260c468d2c326e507ce62b899a81e3289450e8a1f01e223449ef81f301e214749b441f383e628726c2c897057a364446e83531f0237340e591a283e7285446880f103e6282c8c2900b14061f843e786f7232107ce50f88d101e207cc6c287e12955361646894ab01e236146ed4ccf865a1dfa0f9c8d101e24f7c50a88d101e2004466785290f0a0cec19c8a21185207cc6479366999f182c3c5949f0bd6199c66787cf0dee52829fec7e10ef94f7e3f09492a6d300443be48eb93ba270c7a689a691a303c43f5801111a214743be48d1a6d22854468832d06620ccc4758a09139e4ec64da8f4d133123ae50e936911a20cb41998a15061e23ac4e848d193fe287c4688a1c998b14a44d28413198a2ba2468c0f126d24f7c50b860b0f1628543f5801127620ce46b188d0a763182c3c587eb0022353c9d853df81e24da450a8011142e1fac3c585290c162fdc9d8cccf20c2358c15e8337136619aca4b50618c1623427a6c31d20c1333e52489af13fa104c66748d19e9a2342475c2b7264a23ac4cd536981e200443f5877ea64f0c4c4cd51ad945e274c519895f137103c60788a24859f29cc53c86670a420b3a078ca1d1436287c4ff860b142a03c43c5912b144103c65fb80f0a35352b450f4f0d94c2296452d942b14c53bd6a0b8a2e9ca7136426b908b291e359a468c60b10b22bac1f8866b27d2234431286f723590136026811900fd03c650f8a1b09a203c269cd0730d7533e669c899a998736549b94c6f8c16394a5a8d48b143903c650a8a25144e285c8d58a1c817319e44e04011899602e4078801118de2d443ec8f0c96a303c4637801101721f6479d93ff16a131be07880b900221f646378cc30af63204834826f071e046c68d4cc3817203c40088d510fb21f4c14d86f70f2619942998cf90d42134477a83bb029a346c2a98a1f1986287450a936921a3354c50b4cc3948628cc53383f127d2330c2704d53882612e46a94ef581e202e43ec87d30772354414d8abc99f333e43524d1b8fb235443d586ad0aa133e605c8cff002131be00880b901e22ffe3ec833e802303c405c801117fe1f9c2bd8f0c97ff02e407881c100212d46566826b1de9209605190b883831a7c99393ff0dba4ff2008c0f10172)) (q (ReplayFast.packedGroup 6 0x3684513895b13f617ac4f94bff815617142ce87eb17fe42fca484bff944e27a44adc78f057a39ea463c569169e2dfc86090288187030c51145e1836630640e043578dba256ca0b81efa7fe18ea0e0c22f04560a2c0f741838d363aca061ca1f13fe030c3058e9103060d5c4e885e1038228722f0c60b0ec21fc450b8a1d0bc24fbc50d948d144d1786a4d8cce86af060c4e88bff0156167450b8a151436289496f8a208307182c05583570bc235b44e88183142a287434d88c7065a1ec460c91ed03d1231e3058a1d0d361d8450d900b14490d5e73380aa8187287c4ff8e91142a231c50b80c306ae02ac2f08d6d13a22e2c042859d0a062fac4c593ad144d231e50d8e91142a0d5c4e88cc3118e07060e09416918f342c74880ab142a030c1ab859d143a368433388c69a173a4450a80c306ae27446618d0b066e02ac2f081c1036630640f7822720f60b8a685ce9101562854061835713a2330c2ce8d0b1b4329ec3c784f5236e2622661c35701561674661435786ae1f6419f89d086af02ac2ce80c306ae02ac2eb85d513a20cb401c83b716a33e645684357944a0d5c50b4add99a232ea1abc78b26060af44f889f725de23ba061c0ab15ba030c0c189d0818717846b689d11b422e2c3d8832d142e104c1ab86650cd61e0c5a8852d1832030c0f481b3265136862ce8a250f16289c71b8efd1315330e9f78cc3148e29848ba8a8099871e2c50b938f26052b7605585d50bae1f7c56e803928ce365256ec0ab0bae175466191fb1bca368456e51fb807243361db8d949bcb1f7c5128a1b0e1a1f441dd828d0526379435f90cc9e471e2c96187969dfb4e3c46e4cc393b200e44f18d950f1615a48d98d6319853a460d88a2291371c6c3ed91fa83633a442ce82c71136171477e87611e46280c5058a130c1628240d88d1314193c8e96d857b0fce1eac50f860b1e454b6e50f859d0b8a170c163860b2862289c9d68191143a262c34f8beb25b6314452352dba75a26245bf82c71b161afc31a931725b550c60d88a1c9dfb3bf450f50bd8d4242f277ec9ff1d22226c2e2859d142e3bf415b93029e0f0ab4a18489b9d22226c7838a1e83631a6c0d84f0793fe3c1c50b54518dba3cbc87dd0730d6d3c1ea288f070ec216745138d1314413c1ea28860b058e3c1c77390fb28493c1e1638ecd0d423c1a5a8ca6b14da2d4452c4f07858e28747838a24a8a3175c2ea94510fb2182c01c8a1d0dba1c948df87d0a8a328542ce89ff142e289450d8761058e15a49b9890312fa239c5f58e730a01399e2eb85d50c16399a6b0c75d1ac21d5aa15c60b1439399e01c8a1d28ae365244dc89b143d36563ef9464913727fca28889b144e288437c942a91373a44a288a151b2a167450b8a25143628843ec8e6711362872a3fc33b1b3d5146a2889fea8af1b548df54519b2a51441638a2521f63b32a28ce911b2a1f7c2eb85d5144a00e438d91fba3f64162a27c55317c53b9e34d8ee6a1f71a8487d543b807246cc9d14d9593fe365450a54318d421d5a6cacd951435505620a8ca68c831cf43208738a7ef398c9fb8ab91db23d0a9fbc6c5033a2c62850cf5721410bce33a82f2a5f31edc97c52318dba48c2906c009241939e63c68e788be71f9c2f948c3856a230a729c4d11ca520960048824965f1a3459753e98bce0802955c66b27d13ffe15d8ffe8c874aac32148298e3a515c6508bb90f9e176c41453f18fd24ab46bc9100a7371c743f087cf0b8a173c3e8815510532ebc331803905261af48df846d01b1064e33681928923124441445978626165a8cac78d2329242633e8908a46b1e2c91a50a18f16428263dc7b718f54e260119430a41b483407d4873863a21ca0fec7b703f917ce29185f2a6e3199ca275217848e485a8f5c1c523d54496334912480370b1c00d41c78c26071a6ffc5c71bfd4d063369414a54300349504b778f1a2dda957c67b255d491e3c49246a31b15548c64fdf856e3f7a75bc6431d6d4bee39293f0a5a30adc9b84bdd8f162f7291dc6690ee1477e27e8e989f1b0c7c7c651d18b8a3c6a84fc2c7260942763db92faa0d7050c84e45138a2641aa83ec3d720f93c2e137909e9b2b0adc2b4878b1b2a33c2748c0ab1445346e034856b1e59324689881d5076e498a0e3c6fd038e193263ec6fb15452f9e3058f4f18e1243e36a93f6895f00fc48340aba47602ac48784d1095d243e3f3857b1e16243a257ca1f247602ac68d939b144200449718be7067e3a4463e833923a2477c25784d723ae10043d28991071a36742248c91006a13128e8ca211a1719c46854c7da47602ac68d939b144200449718be7287631f2748ca01140e280c8e88a0897cf2f9c50f93410df234ec96889db1a2628243b08e909a7719ac69d4be797ce277a971c6dd0c6a3cd69c4863698fb1e3c9f78f3525f24b8c4fa898b17d631f2a1dc32d1ca53cd650b86f91b1e262c5f5899b1e6a27a2a15ca1b142e16a474854178dba256c31b539b9a36289a9b3c4d716253cd60458f3514354d5e63e89f4a3bf0ce43d38acd23be1e0c17182e50352030c85c5341948230bc69d8a3e97cf283415b8be69aa728e453d8a6d149229d46a98a62a47702ac00890fb8fca2f8c2bd90fa9dcf1f9477350fb8b02160c5668ba10f5a099c868c75f1bfa130268dc0ab0fb24d5c05580110fb2) (ReplayFast.packedGroup 6 0x22a60d881a91152171c2e180390daa39f27bfc6051f9e05ac0908364915306a40d888a91efd506626c8241159d3dfe3f591ef262e135c61e83fd097e17fc2948f7e915347bc26b90c1262e30f497941b183521da445481838362060a99ac23f17521aea8d5c5291a3e1a943be519191d629928a3c7e7235535f646189ae915306a445485c71afa135c26c854d0a96003c5868ff719e935f60d488a90b86136426b854d1af922ce73888b29b4336845204d37856a451a570c9a7135217ac4d248a995c206a475188a91a6e14cc2f3839d285a135c26c800f048e46447fb83c30d7a485c2a78f2aa323136426b8cf51c56153c37b93350d7e464269bc5330352179c75188a9073a50b426b84d9001e091c69b9283089a4cd435e86bf0dee46465a88a75149246445364b5196a2287a69bc4d9001e06a467a8da301da153c99a83970f620cb40ea8e530d4a3612454c1a9115215f499c8ba9281d22a626c84d7115203b42a78ba9266922a60d48d3709ae0ff426c8ae10aa211342618d7d11520e6495a83c3048a46fc5688f2b031a2ea40d381210c0214a468e48a999ea5064454836b0d622b526bed28328812b866be803500661cac0d48ea321822b8426b80f309b24bcc9218de5242e0da27c4c147006a4bcc7c48600a85b29cc535866b2859330e4fe8cc313e950b6a598a729afb06a49c0942d1afa4304a25c3991a39510667a800e9afb135c34f8d7d162550b60d4852902ce50b2a18c33b1b7950b601a80330e5634dc26186010afa4ce45d491b4a70303cc01983af1d660dac45484d901364ce46f292c49d471f9c2bd8c811d460e245648473160218142ff93bd0a5205aa4b0c96127014fee53d86c114d9467e4ee89e513c6467c4ed53f980ce0b5a9fbc02500461bd29c7c2990d794df61898cbea6eb32dc70752db94e629ac30592daa6971a8490a4f2b9e560da2974c75f0eaa0a3c15845ed943627a44cd89b7143a274415a85eca5cf28dc4d689e314d63d344e452df946e29ac1f892e6a5b719ac58d4cf999f22872961c7e5217d1d263a4822ca57b1cd425c8a1aa5774d6c51793eb22414ae619c8bf8a45f39dc4ff521586762fe28fdce3713fd178634f83370bc1473e5928baf171538467088a6f0d16270a8c7c3311b3d45f61d6917c835313440d4517b84d606f27f7c26d03793fae147822c872f09bc1cb4c21813e308265cccb90f7d210e421879a9c0b2d5462b4d5394da52c46a64597856a326c4788ba30b2d34de56886df285906a60d48a1698f3239c46e8bfd89c20b0415f8fea921f1f7c64a41a98ed2030c48781a916332b4412382cf25721c3c01c80f306d24aec8584647a69e1ef2050c3af01422e2a167c711048a4ae20d4c769018645d469b87690186243c5688009048e45ec3f881a917fa06341678fef03da0a5c14c8d96859f0e7435f92e9066e0db41738d6700ae0b3c601439d8c8e28c2167cf0d059e15a463c87871aa50b3e1678a6a83531da4061890f1a6e2b448bd87f11e1a091c0c781a503523fbc88b839d0d7e52a42368b0d0dee38142a880f31fee368c1b682db0efe19945128b191b761e842b48a38963325f44bb892f1686353453a8b1914d945ee1238009070a42ec917836901da2aac9da934b222d34de8bd8d369dcf06b49084ecf804606d458a4d37921e34dc34d86d51d3f4fec31b4d37921e1da40618d3715a138f619c8d3a9a731a7c69c4d3ba16242cc17281b500ee00a269bc1ad048e2ff437086df073903de31d80f70c6d243e50b8a1f14361da40618d3b1a6e38f450a8a2513a245d437b8617144e16a438287871d423a7c36a890f23de39f435a86b7118e00e41f088f1025a379481485010076238c3228ab1057222fa71ec6f70dba1ad435b9317047e091c56a4d379a761da40618e3d1316286c69b8a251a9a45d45134e67a03e430401c4d3794363b9c7338a21144e16a43de87610ce234da71eca151a761da406188e717d624e471e8ecf136e19cc5108ee723f6463a767c665143619c46288a210b52289c6a787df28fe14b271eca1b1c7a473c5134e3d882a286c4e88e67144a15a462b8ad9133638f44db841318a219442d38ece9c7b105419d841318a2341c32885a7037e2bd48aa89e8882b105471e4e0b8826382a8fdc3e123df1a6c7da4f3b876a1f4a77ec3e11f69399e3ec8f3b28822b2269dca1d143e399c5108efd1a76289a0aec15d0be147962099180a36f24b45a793f69dfb3bf43b480c30fb246aea258ea39d461eaa77ece6722f63bf4512517b8ed2030c8bad00b20732bfc8608ff5807203d681c80f51fe943060798cf515a140e6392824525f6113c35e500b889a1c8c5868ad09dfb3c345139375143a287c8d593f89ccf1da40618e670ddf1f9437790969ccf289450b8e67144e285450e8a1b2356287a77ad03912313ace183917b06193a463e087bd07321bdc7154e7ba89a0b42733c76901864f343ef92bd23de2fda6f2c44f242936869fc8a3e99874df44fd46479dea28e20c1c9ff13a2191c50f8cc3015616740c193ad1adb262c5f58c51142d342e34f887c998702ac2e28a268c8f287c4e891e5142e50ac3234bff8f161e3c5404647815617142e185c70b3a2ffc6618d0b275a262c5f5864696a34ddc50e4647865a00e45a882970c8e2c92685c0ab0b8a2a04a448a6c9987)))) (q (q (ReplayFast.packedGroup 6 0x49744944ff58e421af2751c0ab0a9a3a8c2eb83b51b4d3a8e2a68ea30baa3fd2751c54d015643bc7518ad0a22f50740b650ef87664712860cc5b238a00e27d2c727083619627c4d39b01553dfe620803899b71e1c66d87bc9e0f44e41b44ea39e0e00e25f9c4a3094e19622a6c08301562fcc568800d09a21534751803904820dac14d84211c313a8e0aa8cf49c071e1c5134dfd8a5250c26e2c28f0516196a66fc291052a196a5f9c08301564f1401b803515a215340f190ee810702ac7d28082956f277c51988c394ce26a47a689c4810702ac0418695184e135c26884208d6708fc36d86b6810702ac5688009001a134421080831bf90a763909390810702ac3598ad11186134434886991d462adc9418247001a0024079836906da485c37b86550106063414e8381222d230e05586b31d462b4455b824718b603cc1b4836d1c061bdc5f98399144a287451387870f7e26245108b7f19bd020e0a38151073202ac6e28019118614a47c48083019d230e9738a270f0e1efc4c48a2116fe36ec3608a2f147e276c4f988c313492fce05584d117e5380e268800d21852ade8608f7e8ddf009470146b395a22adc37780ab0d660e6438582471c2e1adc07686bf06d20db4268912b944e28942a38a1b0b52285a55bcab701563e965688f07889a1c7c5864ac389421274642423b84760da255bc0ab15861a4434c8ad1001a0024359824709a23c1c0798369242e19540c6826b037a0a7455b4ac38d662b4456180ab18b603cc9418399048e0da47d292f31e161aea7d2c7f101561dfc18784d1001a11248588bf3242e1bdc210865f037e289c9a787bf1316225c4f482f50eca46d415a89d913be274c89589e297e700340048bf298b7376c5d78b110cb52b0e3598ad118b64d9412387b315860da2359c4d11f4a1acc05551b593b60ad44f9511f947227944e589af1e9a29b2359c4d90e3e1aca830d05b00713e9626c80ab2182135c7834f7f9f4a38aa783c4211bfb3e949c84de58dca1eca6edc65f22e619626e2c4211616003a688c4d101561a446e28cc501561a446884dc589b202ac34884d717e710845f98b129afb128424e86589a23136426b948f26cd331632d84a50cbd2fcea47865e83070ce458b40ab8352060c2e280ab1bb61f843e78b198e462bfa570c4131f7d22a6829830681e31fac35080f08e9b0cc48be418389a2060a167cae113590aae9bb8a1e845b2d44513421b942e27a464d899a83631be465c418383521da40d8818281732fcc05c41b18362086c167822c853b42c41af8f0b08da154205cc0b914c9086e11681b10e2208b410d81b10352426c4548345053a16741558399075a4b7c513878727b61f022fcc36d0a8f1e1c3e08bfb1b750aae11681b1048a1adc6f180ed06d50a7611681b103521fac14e940905260aac3a686b685572c6493f429d845a086c0d881a911521fac14e828d052e1d5c26c8033006e135c36d800f037a4bf214ec1a90bf212fc2a3909b0fd6506466280ed00520aac3ab829d072e36c40f546b39c562b3a2fcc0330fd61d7414682ab267235f22a3c03321361faca4e83ad09b202a4186829105160d8c1b5875701da0e5a116c1a903624f242fc822d0a8e1d1c39f86b30786051c688940f26711ace0d481b10a8e4e049044547845a06a40d8821b279217e42a383c301e6051c6e28d110d664ce4133825d06d1371610d81b103524f242fc8547045a0f0c3a68dc5236a4ce26e2c4d9277a379435b46b39b8a06a22a3c1a90fd652749c08039097a1acc3ad82b104ce008c12e85468d6712f43f58b188a8f05ac1b485471a2108b60d886b30362086c860822d035237f425e80389bfb06a49e48dc58fd62c643ad4d7d9efe14a42ff4b19a712378a2fcc1b1163217e2359d0c1241117e610d81b103521fac2fc86b3067a1dfa359c1b10352086c3f59381007212f438792788bf306c40d487eb0a521df2157c787223d08b6158825d04ce0d8a10dc1b103521fac35080f1002e086c2e185c700720ab415783370f0a08b42fc82990eb90abe0d881a90fd642fc35080f10436170c2e38039055a005c1578ff70eba17e43be42af855a1a8484d87eb0efa17e4157875c843706a40d887eb0d4203c400b821b055a1acc19b822d03a62b42359c1b104360ab401981a90fd61a840788017217e22a484d8d7d07323fdc95a8f070eba3714114822d095609b41879339005203b49dd836d0d661df26bec1b1043633140768de31af9360e045899a9afb06a43f587111e0d3316a0c836a855f00cc01b829522e60dac1b1822901da4fd210dc1a903621fac64a81a903621fac35080f1217e426c10d83c3007212f47bf857d26720abc6fe8263072e0d8a10dc1a9036243040a3839901e61fac35080f1217e22a484d821b0db6378c99c93890c064eec255836d0efe0c3c359cd7d198a27a210dd0c109ae06a40d887eb0d4203c485f88a921361df43bf830f0d660abc10d8215267213649de92431bca0632359c1a909ae10049e5839901e61fac3ab875f0dee12ac2fe92430d660da41b68d831afb28e452489fd1afa27926c1c7eb1b063316a208a15142e331415a899513ba276c045841307e219ac7764cc58f0e287c3f59061198951065238a3713c6230c4d64d8393da27ec4f589f513e61e1c83084130cd6360aa16c00d1d91) (q (ReplayFast.packedGroup 6 0x13440464afb946e28cc6978a2e955f1a3c32c474f919e2854394ca1b15f62882046c08d144510965a78ba31cf61382046d1750902023439487230f9e135c3fa8cf3155e1d3c2128df699ff285479189fe99e71134584947d1aba3a3c32d47298902174c679872895833d5c56090a08e531ca4265808d22ea120450a8cff0022287c44d8399144a286c4ff878b13d20af47bd933d13a226dc43e88c70daa259c5474cffa2ea023439485d309021c743e787f50d1e43ea394c4810ba61ca4679c08d2522226e3eb8cf30fa51ca604691750e52226a566c6fd26cd226e50f8a2513d228744ff878b057a2f9a394c08d0ba6120438e87cf09ae1fd43948421184d1ca638e86970e96108435b917106af062c0f3408d86ae023436e8aae811b12048ba835719fe132c3948a83142a285c3b5896d12ce2d3c49689710902174c44d87230fae085c50d9481143e28744e891b71f5e1134391847d28fa2abc56686bf25da4dc4a2180d7154602347ff489b889a1c8c01a947d0d7a1364566907310c341e4976472989960d5c391848122ea11343eb82170f9e0e6401a8cff0ba637e4a3e86bd0d7e1e8c11891dd20e63a3c26c92ed190a41e432d80d7080e19943b5896712da24b445288cf14421ca450a8a1b11360adc1ad876118aa28721abca17090245d426585d306ae1a8c00892e3090233fc2e983570d462a0c3b5896d127621848eb8a1d0dee4aaa8ebc4810ba61a8c50f48618902174c94887d68d474a446d34357890245d426588610e3a00448eb86dd06ae3cbc31a8d63150e063c1f0876f12ce2d3c5d18a1509c2154c7c9836d0d45475e2408cff10c21c7454191751dae1bdc4f4876b12ce2d3c4b28be912da24ec4a98971143616ac4ff82bd1442287c50e85a70392105488981cb15ea182c7318aa3259a0122430d1750ba6120476b91d7002251442408cff15061dac4b688cf143628844308a1ea3af45d42e991d70dba51449ff9468a3af52942e991750776529c22484d7073227a42408cff144228744ff867b0ed6259455694a9150e0c6c9e88991247a475aa54ce33037e48a2a53d23d25e5529624087d69ccf0ec473353a5862a4e928e2c81f10361ffc8e2808f07cd528607283588c7b06cc31e5481944240b4a07cafd25214f6e0d9833505c5169e20b85a6a74b0ad490053678396444a952c18f01ed2c3e54b81dd253a4a3c587529d83ba4a72929c09b2901479616192a4a38b209c3fb808f1245169e2d38500a303015c8064ff187e2418a77ecd5b14ee36563408a669ab71a1c9ed4a0f945a0fc452c45d389a2120426585d30156471414b84d7006e283a2e9c4d10ba6285a57dd1811439226e8c089da8e53280450391811411174e26584fd0e52174c07a80c28ba71ca426585d3090203d40088afb142a226c50f8a25143638644b38b4f1dfa40a257dc729090203d42e98ed711361c6c9b38a1f144a52443b58967143615a450e89ff13d21e2c56fc2bd1c99226e2e984811ab516ae2d58f6a8e53174c27e84810e5200cc01b940f0ea1174e44d848115be288426584fd0ba63b5c07a80c309022b7c541876b12da233c50f8a1b10c3479450e419f90c2067a56fc71b15f5226e01980370e4a3fc22eac72526cd174e27e80370902471414b84d7141d120656f889b0ba6132c055848119421c940f2865b0eee494a2e9c5d3142e1754265859d01ea1c9444d80ab0902365476b89ff0f1618fc50d8a2113d215a415e93a5080e14044788e4d1db6231c50e53a59d2a464e6a48a1c8bab226c26580ab090232843ec8a2483b71a640ed4481899602ac39285d50ba60a5c149917123261af2058c56912ce25944b78b9f169e2fa448e8d4109c6140428185ef0be212040584a0f884245c244dc4cb0ba603d4139859d141e030c44d8ed7143e38644ff8a250f16286c2b48a1712ce25944b78b9f29422d3c5f4891d1a82105ca5284e29c3319d43b5489b9136283c39285d70baa38645418ff18dba4e9270cc0f50ba6132c50780c30b3a285c7f88a1e83df1b740f78f2e941f288c3928e190ed6199466f865b0d7a07845074e198ba6285c4b28be90e4a167428084071c322b42a52c5030be202c609880b119f5528e33a868114c952864b28be90a02285aa4fcbc92051526e1969252a7db4fb451950ab8cea42aaa4bca5b18a228f2860c4e314591d46019803721810a263a882890d6d524e903876c855b0edc9d141d9855a0762a48c669143947c678591f09ab71c946ad548b835a18eaa44ca7913be0dcc5065419a832282a22dc46108b617ba87dc6d521f618daa41ca3d255629627afc8271ebd50563089414a9030cac18354678cea3fc2a32c0190199513640e8c7295f331c457c91fca8830cd48f6541993ba0dcc53948f391e61ebaa07c71d281e113c2109171175e0a44650874b0d6d503e7fa8d5d05263282a04c31b0edd4f6e33e8a688e531ca46ad4ea9944a3aa44ff53cb87b61962455c72711554f263ef8e8ca77b1c4c58253bb876e489a9c0c1dd24c54dde829830ca6cf0edc3eb534f925e2e6a97ec67f21953fae01c91731fd54b7e2938d1ea56b287c4cd8a17136e24fc4f44e0b8ce6382a49fc413038a0c5c045893f2399076e39081daa4bb1c7ca3a52438842376a90bcb131d9206dc01383fca413077419889331b2546d63f3877ca1df) (ReplayFast.packedGroup 6 0x28434a92b9133628744db8a15184e101c009868507e235c2783c4d1020130e65168a0f09c104060f28a1b02023a8c0508ba103ca38d41638a25143a27a45138a1514320fc481488e311ce2d0c8b04bef97d6262c8b04ba18fca425c1c287ad17424ccc08e8f068203079434a810106722b6c5138a17143642748f085a91776262c5f591068203079405086950a5a40148db8a17219247840808bc717de289a0f2c6950fd6333c64581e5001a30e41ed870b0cb6079c66f86bca1e31afc6dd4101935a27244fd8a37148e29ac8b2801318ca1a14080843283cb1a543f58c8b16de079487851f986d20d8c0a68ff6a3cb0e641b191e083cb108492b803703c947869f789fea3af25ac51d51ada00613948b2c3f114d521f625f92e88e2f262c5f5821a83cb1c5493c40a1814206b477840a18d2a02848d687eb23ae1c5c5e9832d24121c2c74a91bd083a0f5420d81e50a5a006431a803902c61baa38bc0a122ca1a54557887d0e2d475e05083f923dd46b605086951916333c38b916587aa47ba7deca25186f157c50a4c31a7de38ca050c6951a723ef40508ccf0e2e495c2108c3103ce3312618cdc518611c5e61b8aae81433ef434a800f1a723b3c3f287eb099e013c02991d70dd600a431a846f014246b438a871708424592050cbd3065a14b4172923901420e528ebd0f10fd61f9434a800f099e136474f85931f7a1f7c71a91e100aa014c0278d3923ae48e40b7812b070647e4173832d23c948e619c911728c947e62c9816f02560b6c2968b78a3cb28545138a2521ce383a8ebcfbd006a10828e8c037056145ae8b580be82c7026c0b18077019921f664a874110f946de3be87eb143546b632d87591b8a079a8bacfdf13fd23ce2c388f2a2c325f447f87871c1a156429d853722bb1e1c6a5879b08b20414901510b8b4632ea87dc1a71e5d42865038cbb141940e68ed88dc987f149c06a80d109f6048c61f501f8d86442a805c7e517c53f4e3d786e51af13e2604f92d8919323245f4904a8ab7061c6e04411881a1044552415d8ab60572762ca2f149a155452c4e9f9b8e29545308555146d399e3f38df98f5a1eac1c38d789b3b3c2c91c4d438d321dfa110c33300f6149c8a18783042608841828d4301a9351634c92089a87518c88b4c899d1e4e3a2f1c98b0f81177e2ef80490bc52e3e23c8594843b012410e4b7189c6371c2aa8a54950f36845244971801602b24a2c32105764572491c7ab08e61822485c49b094e181a020c041021e2aca442cd451911218603e832d17a60b9c1728631025213ea3a9d14500321a8e03e83390a4e47e406a46498fce1eb43d585d38b1626422e2c33b1fd9170617290b300fa09b4014417582ea09dc12881cf110a0a9220ac7c70f92055a1ddc7230e3a108a17ecba90c7606d40d691e308d600a213acaab1b390376099813105ed023651c83f114d90126265808d1f12288c04685c501ba2e3c06e8049011a17145b88a208093037402440f5836a18da024c4cb011a1714680903901ea13440248bd70ba503d604685c51a861f4c01c808d0af64744a0992f281bb02343f18a2101ba402c04684d108fa132c3ee87e30bce1edc29982fd142e27fc50a80f5143e2a344b3896516fe2fa4560890b0b8103d601b900b006a02342e28723203e0eec3a98df928fa1afc34393390ed621844b38b7f1b15037604687e3144209d4268808d0b8a17543ee80f5073600442658a25142e27fc50a8a1f00721e2c3379297151a1bdc4b3896d12ca2dfc49d8ac1082a03743b291e481bb132c50a8a8d12ca2fa44b38b7f011a4a5c3c585c50bce1edc29988fd0c1628748b08e9f264a274487e8b7f1eae1e2c06e8ac08737369c1db86a281eb03d47334275811a1f8c13a8a21099602343ee903909a20126512804913d10376485887710a2229447e86110c261fdc4838f811ec60374a394049942e27fc50a8a1f0f160af43378a8d12ce25944b88b7f11fa2ab45f48f57158235a430886130fee023c7e9804912460e6a13ac08d0fc62884268827485fb02343ee8a2484eb27a4265808d0fba40e42e28da70732135c512871d0c7e1edc2998a1713fe28543248a8727a20c64343876b12ca2ab413a86bf0d822874140c69310f909d615e878b0ed63b144b3896512a62dfc4528be915823d5c6b4879910a225141bb8ab911060a0439b82a504ee09d417e4281857a3d243848281050a0bf61ad8f8105f919263b78965155a52a21cdc64907360bf22e9c5d300713ffe1d887d29f4b26dc191899a91570a844134861806a02342e288ab09b22b440d68ac310c13e462418d770e69170662885c11a0d35a63638f908b8304fc2e04d67835a18da603cc0705e9350e04685c523a20a6c3e945d7a65e37622e9c5d71ad1120638d93d6811b132c24085d3011a02ac6a18fa50d461344265808d01561c746a18e950902135c7ff84209a871344265808d1d46174c24080ab1a864ef43a98d66a0f346b450047539b4e1a8c1dc844d1bf21d4c92e4d678996023424080ab0e3a1f3c7518da709ae174c7ff9187077610840a391710cb21a643ba87771fba00640698009030e28546b385ec9f4b132c05586911f4a331458984d9291d3ffe2658ea3115602aa7bdc699191539ee99993b49bef0f6c2104d438996023405584811a8533ce47b8504811b))) (q (q (ReplayFast.packedGroup 6 0x11d43bb863484c70e143d78da904c601242a6c57f0a9936a61c287af239200246f084798046049c8364263870a1eb43d78479239241c41318d7b005239ec093818920d901c61c28339166a0b8c1728ea300ee01c4910825f005236a43d684790f5d36a61c2833905ca01c41718b351d4601dc9108189001e097c01487e70fb248e49238e351556111c35a86f71b521ef43c68a189b530e1419c82e500ee2cd45558bd10aa61f9c02b90c1070a0ce41728077166a3a8c038922105c606243ec8aab17a2154c3f392471c6a36a2923c33905ca01c494a5221870a488291cc7d9144d239625c88e4a183262c47390c099d733ac5204da9931e24744c588e7070a0ce417280570fca1f9c2f784e327d9251e3f287d90fce0e1450d8a271442251c19c8b351d46285450c85552471251e3f28a210fb2289c3f38a1b1336491c9668a190b461e3493c855317a24bb44a3832d13d22aac012802300fa4c840dc84c91d2236a450b4947870a0b8c1728947227201f4910d22121754bb61c283370dc61702966c7e714361f6451387e51442132c9235279870a1f9c50d87d9144e1f9451092398b4648e465d5247943a3a8c50a8a190b46472a91cc917122a3f4647d8b431fa1472e2aa8ee59dca32ea8e4c3851659448e6e083dd0cbd44663608dac84334ae466d91510432006288bc5cb0bad2dd63b0876316ea189c86982d5021e096c891445b88b61382885c01313c143265e78703091a1942861c7dd20d2174c3d64fb38dba3eca83bc7dd1d950bce4b28aad038a0c644b6893b0cee19343b282f517d20bca7e9c26905653b2e7658df89c8f14fc22c879699fb16cc7238cfd0a013d9e12e82289e0f1314a014ef38aaa2d5a462cb290cde31442098d070b6a2312765cacb1fa5399e34f86dd1cce4b8a6aacd550ca139fe81a85b31cfd344e3c685b31a253a1648c88e71d5d32a60e2831101163424654912c97bf1a6c5ef4e278fd238862c38be29b8b008c11f8d9895eb2bd43c04db5866e02da57ac7830d421fc2462c08f15ea194432786fd1d0911be23784750c0922ee6da88bb04491d2651c8569150110662aa8cc71ef61cb4614863f09fa1d2453689a5138212e43c685a3002632ec48c8917119a23ec77984350a6e0fb41f184870832390446247498aaa331c1f8874909c226bc5a785a31cd133960f1804a8e93155461983f1097213844748b4f119e245c779910b1395040605b8749065a040266dc33911823b0c0a391169883339474a4a97952e10740ee8693198a4a748e5800f1b1a472461d44f988ea0ba499984f90b2930962ff8607183b048c0b54b7b99ee1daa4a1c3311b791b3e78581290c7611d41eb9077005112265bf8b4f0f1240243cb84e104b6043c231802112862d3c270846307e21b3a001c789000600fc923853b091210fa58ec5a90b3e27f402489ee919323247054a9f8f0e16a4689485b9a962a7c774415d90b62c72050c1e5143602842ce93bd02ba289a050c15d144e307402487df014220a451d40a18d2a02843a48c1d16f61c4c3ef8dad0d7e1d5c5fb8ca117e637149a14b7b8fbe25f44738a1716f628745738a14983b307405b8339133530760ae80b7065a1d2434a8a2713d201243ef87130116307450c902b0bde23c42558b7f0eaa1afc6d64c1d92322fac8648e2682bb1a543a480b7065a0cdc3c987b71e0e057426581e5099e3074620800d0f6e13247938dc10316309401a84210cb21bdc8fc836d19b530960c583c31b620dac1c180f8983b02dc19683370f261edc60e8f0697df3f944d2415d816e0cdc19687930f6e3c1c26580b7065a1a5418781e514363b4c3c387b713d21c2c32d8e0f037e262c44b8c3113fd02de0f293c9016e286c0ae8adb9da6289a0aec4d12792079405b815d143502de05b8a1503ca286c9e48a270e922b6c51282c70f0e2fbc4718b4f11ce2d0c48b897d08bf35042f78d4b0f36117c12d8e211ec12fbe050874928b11a161f88a1c816f079450d8f670a364f2405b815d942e16a451340b7a792289c56d8f672232146c05b8a17058e2fbc7cb40b7a472079450d8f670a36285c16380a103ca1d247b393c915b6446428d84cb218638d48ed8a25133628744db8a271432004c93c86851d9617c40ae92cd10e223345f58c6b206a021404380b70612419c61252cd91fe25f44c585370a7638848ae5279923224545f58b430f820e645c58085206a2862861ca271436286450b8e3517df28944cd89e917de326a5a5d3cb1afa430a3a4cb4b09961d241968adb03ca497650c8a1b247b156451252398d2a48225a5c749065a2b6c34a8bd303ca3a7c5a585211ae3135c56881e31b812d2e0f28749065a2b6c7298e9e809724a402590ee8e93079434a8d71066e2d2c56d87490a36134474f47499ae20cdc56d87491449402e26b84d9001e075c6e0474983ca286c6b8869516961d2429394448e9327a40f28d71066e2b6c50d874920163a8c74f500ba20e28923a4c1e51ae2286c34a8c95066e243c00b899b144e285c4ff85a90116303c4c5889717d6468c71381bf080e1d2432e4d7183ca154c6b8900b236f28948b0ca1b220f15647cb509d9316225c73b5029801a3702805c7e5220140164668ef29ae3154c0f28d7100921f7c5f18e9e9ae3154c8058f06820335c40804f0782023c1c0f28e9f1ae3) (ReplayFast.packedGroup 6 0x4ba281cc5cf207137e691f851d0b96445c9138bb9162237e2620cec91882485c20d93089bb30ce42948b78894f129c2ef4b118fc2376428e85cb07721e0478d830116221462a5bc69b199d260ea5b807301d6260c1b254b78672493aa16c6dd165a1eac094802904d61b3c70f54238d764da44928ac90d0a3e4a979c6992429419637187ab160211d47d950398ba200e2802d005123133ce67989209c67148c5914e2d99a23aea6e0d07d09421ada05ec11b19e901be05e80bf007a01ba5fdccc50cbe3704984942c97e30034004948f0caa18da4b4c7e72939188e9b4863a85b331644b38ba300ce19ec362906300ce0c848328623128a0b640898c08926b1f9c3d54893828e051418647a19f821e5a3a0c6670df6508c39a47118c16183c0e7407f806a01fa387c3110e1d0fa63fd83e915711c3e15a8bf111262b92157c70d0e161b5c6f186d50d5a1c443878039055e1d040a686af06d20ef23a1c2bd126a38ca3a0c741075e27fa3a0ca25144e0ebc5e386f70d7e0e643a087bf17f6362a3a0c3af178e051c0aa814d0dee1afc1cc89ab0aa604ac979874300fa371a157c14702aa1d0439f86f70d7e0e641b68f0b25e61d0c8ed82af075e0e4466787a10f322a0453e8a6b14e625a43df47a192fa25dc5cf8b430f7e29b453f8c7114e90abe1b682af07060ef2157c3991436289471682af0f4229b44f28a7513fa25f430582b5207152d635b84a10d75380638f8e00a0e341c401b824506c60a6ca57c4d309a2504e35b86bd08da1142838d41305c60b9489c907106d1504e196912726a3091c939512786c60da41e1814d087a00e42ec872322f21de428c849d0d7941c6264804c92d71404282859f12d53f9e1d68fe69d0b2b243f2858f212d397e293833900f60342488c035006e0f02023c60b07d60fcc49c878d17821be448888dd0f7a05fc4c488fb0a7614dc02384871cbd32b6a098a2c8ba742542e98fc495b7246448b88e716fe46b489390088d0b3a8c2c980710d0a2742166c92f11ce237458d82cd09cd1a1650d8ea30b2632b43f28a1914423a8c2a98593195a285434287d9144e3b4c7424685942a1a147518593195a1f643f28553067614846de8fed15b63a8c8388a26a587246465d507194321e346cfc3cf09e934fe5378ee514c90f3e4c588e7079e2b9c5334d3791ce07ca1e1c36906c605341e14bb3976652fa56aca17143628844778a1e8f4f1be483f4685942a3a8c50c8ea30aa632b42c987e50fb2286c71a8685122e1e8e65d8a208d0b23ec5a78ea30aa632b42c987d91c6a1e9c3d1807109c20f84513878d0a7614dc06b843926a251cc56a8684995b285475185530b2601c4a578d9f195a4b0c69b8ae3942e27444f48ae3133534de50a8ea30aa6164c03894af1b3e32b4350833b1a86285c50f8ca5129a2872656ca151a7e4b0c50d89d1143227a44cd8eaf11da22446568d369b3f41c46cf833113d1367e50d8ea3142a52bc6cf94b3943a28648e58a20a0e32854a578ea30b26154ca5990711a7e52d4a5e94b707e213844718b4f17d2245ca5f8c51149e3aec53754bf9976290aa5bca3f14ce23bc53254b594b628f465294b514b141c6a598a15295e3a8c2c980710aa6286ca5b907113a152f634f894ca0e30bb462b88ed112241c41b687ad0d7e52ec5378931165a299aa5dcc57169e39a2a5bc9a3135232ec48c88e715ce2694a5ac69f1d6d52ce75185931a860cec50a94af00e2154c50c8a2113a2286c742c99b1d0a32ea913cbb915fe38be5dc87d3244e38baa58ca2b145a28a4676cebb19da3142a57c59d295e1f3c58ccb190fa552be5138ea3143252b62d18a1aa6fb0ad49be54ab8b5e3d7a5b8cbeb11ce525c5b893a0a95328e45168a2b27da457aa53c32d183206cca5290b917a6143405450e5a1ca46eaa52c32d217200cc0a881e90f6151f60f69210a023400c270882d00ca016c8085473848e0da2a37c70507421efa9c2c5591f8236b28d8c61111f93fae3f191b09ecf498c0198fea8347068c7b39384a8d3414c0548145025551465d48b8d8c6e18d40da8b8ca88b35e484a53c58072079c9e24ddb97e6376a80bc69323d91bd601b871f202d09b613686f4a887258c3cc5413a7da17ba6cac76b1ab6365265fc1dd0d2e2cda5a4c06703360c4415a8cbf16921022a01c5292001500651a855f14a54ffe7a0940115454f5e3c7879114924f2e0248a3aa76b267c4dd8a291e9a28fa9c7cb651c194d9e50182bd13d94d0e1958ec2a67b287c992c677136d4bb691584ac983b30742ff52cd830e079a595d02f165640d25f6c5b317da40ba94ac78f0f2249e651392478092286291cc6810ed5482634f9208a4571ef414387c0a4431a5434c8190a2a712e42ac88ac97232e4401c45d796be48fc2e585d7042e37e6a3791e896bf37e45c4858d07121eba4a6c6dd0f5618d423a894c911f1f9c7e2836d20e2223c5af8f64a18314748da50719a6e27a273dd42b11b9378610b87d1094e1f4a2a6cd7b09e248aa131c0fd02de04aa03fc037078501c603f807104c60e142a68f930dba002c02782e50eee30f431a4947865a0b922a6c4cf00e101fe4a3826280e3098c4a3915304c61f6403883850f461534838807f08f308fc6bd407f9cf6062412f800f00fe049c23c82e50eee36a61ec863480ff01fc01482e520da)) (q (ReplayFast.packedGroup 6 0x49ca4c9c3d7099221b636e86351e5e4b8c98b80711f610f5e264869f218221b469c86dd1e5e18d41fb83d72845261e4cd89d114322d54757493fa64e2742475c69f242a005c2f048d1831e3cba436c69f09aa43ec00747e5940a28044cc8eaf139d1ea65128bc711a22852376c2931f2a37dc7fa45f399421c7468081550bbe378470984a3190912062f98137890204dc2c5c4c91429120609b8d3d0b161a54350866529921f94240909b212e312c5168a2f145628c4514859f0c16104c69a86f70dae3ad40138b0108e21d6ca0d82b0890327fc09b8a151a7a28642c58695143e53243c888eb142e1f9437687a9090221b4742871b15fa167462888f7143a182c4e8893d856e2482436ce49252240b23d4c58b0d4223ac3f28e211d991cfe2098af718a11bb63d484c9142e34f450c87a90b161a84a6480190dda13247a3893d0b3a1f942d9859f144e286c58285870e7e1eaa3d4c13714291bb6436858b0d2a1f943d481370dda28c2436c7a90fca1bb443648eb8fca1bb2436c7a900e204dc69e858b0d4253245178a2b137227ac4ce8a0127d6182c18b8791057a24fc3a18a2916da4d6a3d4c1371a7a162c34a86a10cca532447587a9189628ac4dc8a3113d626744e993d527d6182c18e8013056a0824436886f1b5623f45b6878d223d1ea609b8d3d0b161a544c38a31099224f42fe87a914e9261e6b188eb026e34f42c586a10cca182c4c38a2b137226744e98a0127aa4fac18e80130f222c0a4c3c58b0d2a1324475860b1ac61a8495a48eb826e162c34a86a12992276c4e08a65145e27cc4d284c9195228fa215cf6513250a7e1838305130e00240f441378fca04dc5b6842b053e37843d493f129a50a7e09b858b0fca120414f940f20350a7e09b87e509020a7c5b684dd0b161a5435094c90b3a40e42968bab23224ed2215c13709ba426c475429f826e2db42c586a129921f94215909b17420a7c49e859d20362bf41da871a885704dc26e87e508561ea4a4e86d71a7a1f944dec7ad1ae63ad2475cd3d0fca2f8c36b870d1d561ad23d4d00f127910ae09b8b6d09ba1f940c194d50fca4ab4880833903062db469e858b0d4212043d482b11d6a11c43ad87190e3651dc929429f9ffe0ccc1d8830702a6492a09bcd3d14321374215858b0d2a1a84a6487e5026e23ac14f832d1756453c41290ef030e1434592429f944e04dc3f2842b137a0fc4038858b0d2a1a8433289b713d2287c4ff829f133523ae09b842b137a01c469e858b0d2a332426e87e511d62eaa09bc42b137a01c469e858b0d2a1f946638137199327a450f8a27142e27fc15e860b1c7216cc98141378b161a543f2842b198e02bc4de8d3d05da527471a8a271992155409b8a169993296c51e8ca5192f154c84a49bda9922872475d3f10a5910aea648a1d0b161a844db84dd0fca10ac4758c9720b123ae2158d3d0b161a5435094c90fca26f44758a26937b293451d89bd149e275c1f88f4d0336268477d949d125638d486748eb8b161a5421582ed1a7a1a84a6487e5284a426c84b8e350aa628741f884e111c623a45f48aeb287a33246528137015e23aa664ca411992275209bc78d07e2138447188bd0a762fa45a18f7d206a3d8c09b9444a84b162c34a842b0d4253243f28a170b664644a4e9425289e287a8c8d191289e2872314c5b3142d10ae2c58695143e162c350866529921e4c50e89b713d227441f881c5062210ac6188628a6b74d6c51c543d937631444e1493da99224f450e4ae184c22b1a49ec58b0d2a287c2c586a1127a2db43c98ae113a226dc4f481c5062230c44ff8629189650f2570c9d10b161994350842b913224ec4078895125a182c4db89e9038a47340cd8311041210ac77d493da992287450b858b0d2a287c4f4858b0d4234f4a6c8c4b127a104c30591cd137a26d44d8879115c124f649e88f718a153662c5869529921f9450a8a1d143e285ca27d44f194934f62c586950fca34f405554d78c164ad2a68d4d113dd53566f094d38e363a1638694ce98971f947428c4aa9a329344de89d713422d2451553b5a76a27522c5c6d70b1541664cd89d11e9a2852816d059207240b2a67c7d102aa1f3a38dc0390bbe1c6c58254cd93363d344db54cb82aa1f423afd4650a5917f652085b3149d07fe0ff8a4c8b171f943d587ad02521df42c5802904ce1d7c2fe90d08b171f9409480270b16163c23892e90d0a32541c754c98d361f944a654c78fc2172c3e786530a3146868f4802502464682406cf9d101a2f6aa22d22b1ab105fe30988fd02fe193a27cc3f1133907be36e8bb103de13e274bc3351d2d357e2ea927326bd2e3e3d78b8f0f5909be324944504de3f12588d17917ae357c01c45d78fb2147458885d69a1f022c18b8d0f19354196832942c9b5f167c4774269866e06cc140822f04d236baa62c51d27f9530e3c1877f0a3a1fc29efc52106721a7c348809f22a24d0c41790b90316518ca5a8bae9b5f06cc6d74da9801a4f7a04cc0991b52003a6bed3691afa41f2645c69f19153ad63d58eb50f59530613282b0a97f0ac43ac54bda97e0e2c1c68b89297952fe3ee9308a39301dc8e454bd9af241a28e4c32b05c913e627c87b2929f01243ee859485fb472436e9095165a253c09482fca6131eb43d786f31af148fe039800ea44f1bcc07a4c47988e) (ReplayFast.packedGroup 6 0x274426887e123b649cc26984c9014e1484252872d0c7e0ad451386f9032226dc4ff81c5062232e41cc8cf51b46046c37793f5072e387c9bd44a59a3e068c3f08a270e5a4de2167c0a7059e4bcc50f42cf94360b3c09b8a21014e006427c89e9094a1f9c09b89d10a2a272c0c88ecb136914564e882b5094a029c29087e70f020c3c860866524e605cc26484d1142a28645138edb07e2066c7658fc513fe0db489d909319661b1436188a70c1a39546c844a58fce430409b8df90bae1a92167ca1b13a226dc053801909f227a405385151442129450f84c90f6e064418882b5014e006427c84d109aa134c9398a15143228944ff855f059e287476d885b16260db40c78ce320110b3e34583f1059d216e3488b13291e06248fc8d22894b287c2528a268a2b500c50f45118b961f3a27cc521099213541998f88894b500c29093fd0b961f8458b94c7177203148f4443d80fe52ba167c6c110b5076e380825483471a7c94f40a793a2068c23f84c909a2076c51380a7142a0a7614e8a18814f1344264847f014e068c0ed8af7144e3a7c50a8ed3133652ec510429d8b4652ca0edc0a71435068e053847f099249cc2688a1b026e289c5128ed3026e274474f8a1903e604dc74f91db11c6239c45e897d0a6e30e49638439285d05ae62b84e109f22692053c51d0992134426a84d3014e144428985cd0b9205ac5b790c11bb61e0c0ed81a30b35076e26484d324e64a7c167416b814e17242e680390a3a49cc0b586990d3e1a840e982cf0fce1e0410f93ae82d7029c2e485cd0072144c28e84d509a605ac3f58c4b17aa0a6c5aa416b814e17242e681db0d4a2bdc0b541db814e17242e680390a221354269829c82d71324268816b0b35068e19e928317a905ae26884d524e62d5493e8cf523e6368a053c51d0992134426a84d324e605ac0d181db067a1e043f3859b014e14648848423094a2c32053c0a7087a142e0a88cf483b7076c0d1816b0a3a1354269869f0d420b3c3f3850b0a324fcc05342cf88fe46a20edc47f02d6068c28e84c909a649cc5b790c10f060cf494f91a8834749cc0b5851d0a2a1e0c19e81d70992005c0d1830f21822dbc26a82cf09a2076c1598229031222ec89384fe91771bbc92f93f48a2b135428e816b059e132493984d10d320cf423887810fce145432994af048e13fa28ac6990992135426892730a32029c21e815108e233d427f42cf806a2c0a0b5c47f24e605ac0f182cf0a2a22ec70092828a2b1a5493981e30a3a36341828515014a1ddc642898711db242c24d8c1c91771a5493981e30a3a24444598777061214540528b07190922ce4c3884f828e47a2167c16b1a8a11c493984c909a2430464185151b1a4a1427f416b8a3a11fc00b84c924e605ac3f587e7109e0cc40ea8943117606341ce919f031e0b3c033822d22ca2d6c96d42cf859e26ba427c99b08fe11c41768a250992285426884c923b6274470880671442286450f8a27136e3a847de801309c6238c47488ed11ce2d0c407884f12fa1efc6b490091eba22ca2cdc4ff08e3266c4e8831d136d05ae28e84d30f020cc42858cc90a3202942388987026e132428e878106621df4269850b0a3202946648471130e1a6c01c84d124e605ac01181bd1c362d520b5c16b2446181c25f859a930f47a48d0816a88e314743c0830f0992134423886031f9e49ac3d7898688e314743c0830f0efa13242688ba102d6181c25e84710d4a2bdc2cd4ba18b1a0474094898786ca13fa285c423092e00d4612447f89921344269927308fe142c5d089870a3a172c88b87cf19a246cc2528cc899a3172c8f39187042e4ea24c3d27309a213242858ba11622261a664c51906021e0241cc60b1071261e26484d124e6142c5d0898722f22bfa4c3c4c908fe13442f692730a162e844de86bf15ee285450f8cc9252a50ac6b18986999328145038a090aaa24c24c3c9871435312e3be8fe30f0117662ec91ae8bdb134426492730a162e8426484d11d3e17b44be9179144a2bfc61c4ba18fb21f843e48e9f174225f45128c39048e1adc35f917e9873258c9b94ba18fc21f642f64b6d99a240222f6c9d111ce3a7c0f9c1f31429142e933850b08fe132426884d509a649cc2118b6d0fa61f5c3ec87e11d3e17b428c843d19ea28944b1937312fa239c9db893f09fd2d5e3c4915289ff28544cd89d109fe28622f6c7e10fbe1f6400b87790eea1c942f68f67291e062c1178fd305661aec01384508bdb3a7c50a899b13a226dc4f485ed063a0ad4589818f16ad2db628592730a12176c01c8b6d0fa21df43c08e1b043e0cf25b6c5db0f8e2d56939922d295d142e26a84d30a16176c2ec851317a9142e3eb850b207e2afa285c7d308fe1f5c39184d3084645cc052911b0a3111fe2858e2f08fe369c26a84d30a22176c3e393908a1749cc41487c90fca142c0eb805e8fcb46cc20f8c848a1720a43e4850b0fc2134426487d91d3e1f2c3ef84d5067a2de497387e515fe0ed4581c41f014e14623f2d4d112c64dcc4be88e7276e30e44e8893f0fca41e47aa899a8a171dd4285865895ef0f5c09b86dd13261a4426480ab15ee41943ec927309a61354581931717622494a5a86b708a21cac012846b00660a6c07c8cf526612c0e26992730dba3ecc85a9163187a35cc7c94af78992264c17e877722ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c27d84c9144a18cc90f836d288625dc5a18a1905f740bc50b41a99346168c4d040c38dba020c5d486df0daa1afc69c81a9105e42b469c81a92986030c0d8ca791502291c5398d1314a9030e69c81a90efe1fc43c185292986306406194a7217201cc04282e506da510c4be8beb1432289c81a8a168187476c8f08a2705f606c406141a9a3b60c3c19691e1144e289406180e9035206c62af8a1883534fac0d840e9a56228c2061cea11355020e0748083018606a20b2c1270199030e04184cb0d22134402486dd0daa03a43f889870a5a1df2041c0c3010601245d486df130a13440b284d909ae003c0d681e3266642b40c6832b0d621abc962922912220c320b2c0e909a21b740248083092e1b540b28a79150229f4972821d99aa29ca0b2c21d01d2030c26880490dba1b5404184970d7e0594508896716fe1e5c2658a5fa6363c8c50a4a118ede1dac1878a210d1247b433789c282cb01245388a7702ca29fa4c2c74914460124513808313fe012436e86d501d2020c24b89851442012436e80e90106125c7ce839f12ce25945bf8b431ef238345ce94ab143526164fb89f11f3a259c4b28b7f16863b447bc8dcf1ebd231e4138ac08187132c06145ad8ada5132061c04901d2020c4c29421130a16b402486d501064bdc4c280c30dba1b5407480830d22288402484d126764c4c98884970b523b3499b931b118e39a24c2c0c30dba1b8436f908f09a2402a2d6c0490dba1b5407486bf0b5a277c4f289e313b2274c4c2911c8b5b1b7451280490dba03a450886bf0106125c4c285ac94231b5451040c380921b7436a80e901061afc06184cb142229e45379489259619d45bd4a118d7e28445188a73271650643438b7a9423289424b86bf26d62f1c3cc498592fa2e7c7ce41a9899606a20b2ca5f153e2912061c4cb01d2020c26880c281d3132c36a8a2101d2059451147359ef20a844c2416589a201240b286dd0106125c5d480ff0e6a282c5188a7314ea29047ce896712ca2dfc5a18b9714211cd602484970e6a2ffe0248a268e6b2f1c39a8a24978f41d44be47358df219bc07f86bf0f322f1c500876b1ad225b44b28cd512a62d0c39a873722921efa5e3c6bf0f2e1be43378f57178e117439a907512a12f1e37c866f01fe1afc55c8a8d12da25944a98b430e6a3de4567c7bd08521efa508cf791ad23d5c55d8e9d1b0d125e5ff8bc7142106c65008a3314724d6c4f58a3117fe0af40d841e1834e4e1a0b2cad1092e1134356816509a200e40f08c4282cb125c22680e90dc24ce40248ba90dbe1b7436a81650b8e130c62f449795a21b7436a804901d21b8499c8083175213445678c410d7a3a3c62185c30aa2045c331849718bf1fb43024c43801a48a2620c71f1bfe00e2567c2431fe9152e75f876e81d3136456780e90a95307626580aa81d3020c5d480e9099602ac348854f183a1c7c9228cc48a971b8499c84cb09a202ac348854b0aa21ab45a5454b8b8e170c2a58c1d807248b47fa408381062ea4076854b15a2298e67a927d161917e61cc85f88e931b745124083983a2ea407680490dba1afc265808315a233d4a39839906da04a42a884d1089a4a0c53187491449298e5d480ed15a251cc0948551089a012436e86d50996020c36f87ed09864e223a4cc4114fe4c2c531876f0e9233da620c7870a8e4b5c3ae8a8512f130765d480ed0dbe4f8a60acd150edd2e8634689c496b313f42f3859f17424b82058c96501622d0c9154319863225b44b282f312762ab45f491eb239a02443b28b591e92374c4154c018216044c2f84bd5856a31ba412c09f066600644128cdb25b1122624484e29773180c30485cf09852ed653c878923a62e860248a5096df006472f83390a4e33740a284cf099202b2153c07b2651081633681c510de225449b8989040a3f6c9a090c9054d2d6e62f818c963b3b541c38acb1ae92c5e0429034960f0e341724b038e3a32849cd8d010be6533c1d993c50bbe2a4e24f8b0c930f1a447438b3128fe1a442938c01127f31047538bfa92370ccc04f8c1524e5242e0aa8c5a917701ec63148a79eea18aa436c93f13d11d764f88b1d13d9171629385c4842b196c10a875c90b70cc47f646f3866e2a4a361c33b1a85145690c8d7b0de64262167c95112a6225c6df82ce853b132450a872d09a2132406287d9053a28645138a1f0aaa168c252c78d1769108e14b81ec859f23a448d84e30bee015c7f9429d8bce1fc414e869110d90a7650a829d144d031605380c5059e4d2c51042cf818a0b3c31f80a70a4213242118137094a2972211c2cf0a2a031450d8a21014e14845b787eb0d3626dc268863f0846476c2648a1513a2287415a83f10c16066c45f892b1df5027604e85cd0a31108e2698feb0b96445c2118039013a14622ebc69b1a9d14564f484f9814e49cc19984f918420062062c2cf0c7e029c39680c50a2a006427c89e88a2b148426484d324e6347c0d1833b184227c43f387e1198503160538521018a145468f87e71435145606284c90e5a0b3c31f80a70a42286c252c7e70efa419435240c5859e286c39680a70a4213242699273094a14543c0830f0bae172c3e785cb22f20eec8f480c50a31175e939872d09a213548ed89d1056a289c37c8191136e27fc0e28cb9073233d46d1906b0236310c71186028a2b) (q (ReplayFast.packedGroup 6 0xd268ed8e9f0f2e25f44bf88e712a60eec0339003069229421ddd1db1d3e1e5c4c0891d077611fa1a4ca4f0692292a23fc9a303523b721ddce9f23b603fc1dd87f11cb110a602b9002877728844c0891d12ee2d0c4be8beb0a424be471a94970f7a0a1c67583bb1e123d4c67d4427815a289a1ddc981123a5172167c50b148d033e0568a270dba02b435f86d5010601cc70880cf1442287c50c86f9136e27a40e284c9142e41fc2098ce6819f384451080cf144e28948ed80fd9d4228647de89aa819f476c0678a25144e287c50c86f9142a26dc4f48fbd23760714456897d084e5212067ca2513a2476c5138a1f0df2286450a89b713d23ef48dd8673074a0ad40e2831119b2462c456897d0c26184421488e7112e1fec273803d225902f61cc80bd23c902b607e847f019e1b7404187cd015a01cc5d480ff0daa1afc6b182ce81fb033c1dd862f0c8203f2167ce9f140e289450d8a21059e287a320c4d30c890b3e00c8a1913a228544db89e91b5a1e2418881c5097225f48c582cf0c82239c3098611054620b456c8ab2940f28944c2ce9f143628644e88dad179207ca4b8ca25293e36b23ceca25142e1e242cf87a08c8b135493992fb28f91466004800d25f600e457f879c87771b5403980cf08fe1e0c510830f0dba020c3e680ad1d3e1b7c35f8e1112e2002400684db25f6031450c851901b20eec5864519943e28944e889b713d238c46d68789056a2d5c28c89772316191404291ea92e3485c1ec8ec888ff01cc07e852108fd2326718829f9e7600e207ec0ad0f9a020c36e86d50c65033e36e80830f9a02b436a863300e613e2056c4c9015a1f34039808317521b7436a86bf01fa149c26784cd09d6003c46480cf0eea1dec14f87cf0fa2422c054943b093e0ec492240cf801e1f34039808317521b7c36e86d50d7e18e42388a17031e0624067850a9193285c51088c90a1503f636a87cd0dba02b4039808317521afc26784cd001e03f431684ef09e61e0c1998a171442142c464897113070ec47154971872251a44b883b904c525c63eb830d248a127c83e40fd815a00643e68ba901fa01e41998c3e81fb133426780ad0daa1f34039808317521b7435f80fd099a133c0078a170a162884464829f015225c41d8898292e31f443bb8306853f00cc1dc87d10fae1ddc14f48c98dee1c9439191b300721e7450d936b12c6384425c8d9a8f3b039c67a40fd801e1b543e6807301062ea436f86dd0d7e1df431c8471142e063c0c381890a16033c39287230f9200e418692b726d6286c07e89df13ae27744d888c9132903f6a21897d1116355c4ff40cf8d7a114401a849f02de3c5c1c880fd019e154c09580570f3a15644ec8fdf140d1e764eb8fdf1409142e53c8a7314aa272453088c91359033e067891716fe142a067ca2513a22f2c5028a070b3e4282056c4c9142e1b745d4808300e61f344b8807900321afc4c280cf010a4acc0568391142204ac4be85530a1728944b1936b0f3902b695984cf099a003c28580ac94232fac50d902b1431261636e8ba9010601cc3e689710a4e01e435f81230242045c27d83f9099e003ca398a2513074daca21897d17d6286c50f904b143125c650b8a1f13a2266c4db8ca913d1033e03c8527019d25ae20981c51aa923be62893568f9b1f843af87cd10c32f5c1dc8b908f9b20bc3af87e101062ea436f86d51bc221840b48529003246845dc85cb207217443e6812705261af4067897108a12186039875f07321f847f0851d1a3910563928723082a00e2319ca171d3e286450d859f15a909264cd89b7062e27a2061c1ad1dce38ac97f81ec80e718cc03986df2162218441780830dba1b5435f80c31b461f5c9398fb90b3a3a7c5128a1f142e31444788b7f0f2e2ed44778a1a8187092436f86d500e618cc41784c7216221840618d3901062ea436e8423076a0ecc3e58ee700723ee42c98983001e0f741ef84a8849301cc31986df2162218412480c31a721f441cc84231dce49cc68e48618e4a1c8c3578039076a0d8a417c7e10ebe0ed41d98b908c6709240618d3900e62ea436f86d510c218bc417877b0eee4ccc3198bb90242047c17446338dbe020c6f091570dba1afc31989850fa21f3c35e81552459218612480c301062ea436e86bf10c226140d68da9243e13241b68a2512d625f4a214985a4e63ee474f8a2512c61e5c4be896b97d6286c50b8a1f082625aa319c0830dba1b5435f86f70e4a1abc0f689751f723a7c7088a21144a258c3cb863312fd25d60d6818c90c3092406180731a725314a25875f8fc21f4c3e887538e4a40e238bc4e1142913664b187968493030c0398d3901062ea436f86dd0daa1afc0c18e3d00ee288419c882f283a1e0c5fc87531c221d7c74f8053144a02b44ba89630f2e05444bf87d712a61bdc95e40c380e634e437086df065a20bc8568c19294a42e402994a7001e38f41ef80c3076e32246af40c3849200e439186bc80e72ea436f80c3216238f426c832d18ee20bc1728073294d136606186df1c7a42c404186dd0daa136493986b1944e286431491db0e2e13d226cc247035a368c97f83c28187030c0418ba90dba1b5426c832d10c220bc29187f10efd136651391db0d7e478426c87f11916384450f84c925f228844c686f90c67254c95e44d9a3c2289c03e86bf0b12) (ReplayFast.packedGroup 6 0x27fc65e87e10bce19ac3058cc50bca16743fc82bd119623f44b187910f9e28ac37b8908919720bc4ff80490fc214742948cbd0cd633142f2859d126e323c95547f98c1627ac4f7899707e2104c3c8850518a6232c49b843108664aac05987310ff1314e1f8860b125a2d3c47e8c5309c2358c64b89fa998b182c29188f111ea24b4467893b174a27ac1f88413255610c43988624974b23c441789ff00920af45d288fc997b476453789f70da6182c15e94988da71b4c5214cb79d622fea659c55f202126864d08067145532a649788e70c4a139402d8dfa977f1a645df4ca3a0b63ee485a824715864a0c01c92b71b1932262da80890a05320e2af8488850b193c142864a966b0cac59a48c98fbe4f342ec88c898bf0ad4621c19b11fa0812600c59f0ab2259c4b2896f16fe2fa448e879b04b623ec2818c010be223f429d8131008a206c1a69292988315946ea4c3f8fc635bc81c87ce98630db47e44b458ede2d1483f4661a4f61982606c6950fbe4eec38993bd170e1d541dc8499007102de19680b697f332dc6074bcf8b7a43fa5e5ce6b28a92f2681c87d480a301440a584d480a301440a5800a8e07206c80f819d0c5511ee09780e288bb2f3c3818ffa87d324cc182401f803e119422e83e91dd211ea5e3c76b170243f25dcc315056a3f6a5dac70316752e6e29284fa972b182c4968b7f11fa2e6c16487989723188473a4b7b8fb217ce41485f296af14a48da4b4d8a464002591c5c516dd2c5e2038da496270cb42e285271cba01ec1538b4d0032034413586a319ba026c014816d0fce4c02570c32d060a2c940a891c695ab0cb40f18305164a2b360a880a89327264c5fd4ab38546082a549c69125c52a362dd8b9494ef19cc5728765197918ce290863294e315546d74a61831e2f7a52fc8610ebd284634d8b22940b15645024a078fbe42fa502c59f1946412a4ebced51b3a42524d5c413119623c42828b29011227824c2c33115e9011e2d185550f4e262c473804709c116363868be30b1a35e45708fc491df1d849b0911491db2fa42d548c18cfa1b140cc8f1c915b111c01d402d8f1214ec29b800301c600b421f48479c3a20960d68fb88f9b01945b5479d8ede259c5bf8571182a118c6a54769a81a449455d474b8b5e04d42f847498b5e4362244cb4f09111d0615d806105a91ac63ee886117ae40e43e943e99e6e189c312819507d119163ec87d08c8345ac27144919dfe1242319c91b104918be3c98a5e8bcb13f447745898c161d022aec7691b2914662b48b7a8a270bb461841a3801a068a286c00d253d142e3c7946e851f13446b84289851e0a22277c70b1c2904066da810089d7199c56640fb8996394a07cc71d0d6903ae9b28ad0801f03ac00740ef81de003a051c0a3001d015602a800e809f013c007405380a6003a01dc03b001d002e00580f88013002407d44d5801203e2054c009015112567de8a18872349cc24a830903160c1c8d98391099f2ea4a5a4391892a0c1c26a830924e646cc269948f099200941c882e309f22c4c1fe92250c761d2c2ec4391892a0c24939830723660ec426a84d3291e062c09282e707221e4c24dc7492969125693984d50092029424a83b122aa062c8fa8db0892b125493984c9013e459c05284d5013e144c28684d309361f5c391935c893749cc26483b7236649b44cd8a1513a20124190849b09fe1f744768f1a89370c840248a19143e13fc50d94811d5e30345464495a4e6132404f916709f2288a23fc1a723ed0fb62ae83ed1a2d06c636e808304c61b5405e8a7914e64d8c5468a7c817b020c36e86d50d7e033c05e8427036228845138a1f0df2286450b8fbd0b663362213c6d50dba020c03980ad019e02f4319869f27fa1f844178529231e0eee43684fe854328643c48a2484c72954530859f148d08a642388da817b1b7405e8a2481fb11fc4d740bd815a1a7c90a86bf0dba020c03980cf130a02b434f80cf01062ea436e86d50d7e531428e91db1286289c9398a250452091c05e80fc8453476c8f080fc824348f475d40cf815a1a7c03980830dc22ea436e86d50d7e132426784cd228a003c0d3863907c213ac27984ef128636f418780cf27fa28840908a7313f629844d68a470972104c338808b1dd904864e8801702420e449b58263288600cc4be82b3112e2fac11481bf14360a8489691d7059f266c7f28a16854327d44f6875d18a1048628c8723161a10e450c8a1b0ab21e72067c0ad0d3e133c266800f034e18e42758943228a132404186dd0daa1ac2056c6dd144a1b5436f8ba9010602b406782a1059e048436e842723b601cc35f84c926220eec2d989d7032228121ddd36b069226245bf944286931ef49d693148243148c2c484cd0992133c007811702421804261849509362c32090c2470242046c07383630bca49f4549412199ea298c24f9282822f048408b9472859f1b5436e80ad019e0a8421380830d7e1fc472e84c9059e38445108a171d42338450d42a18dba289403989d1142a1b547088019084e033c36e8083015a476c0398ba90d7e0d241dd8a190abe46ec4be897f12ee2fac4a98b430a16288437c82a120fe13e44dd42a18df20a82285c9a7066614a40b488c101a62c5c52042a185da1cdc1508a1f040606444d587bd028222da1ddc6bf0106109c03390e51431))) (q (ReplayFast.packedGroup 6 0x2ec43d586cf187908d62b584df046a1ff2601d4490f552e9604f927496c317a47ad40bf8216043c05f4b33801a269a52aca171f96086a2fecc2d0f7907fe0ff89a513e6326c51f45eb950e07fc2fe85b30bd6295222bcd4b0f4225dc45e853b0d82352c4bb8b4312fa239c3de87c124561bfc09c8aa311aa2ccc22b83eb087d2cce97e84e7007e3cda24bd1db1d46125a16fc2df247e2ea431b4b31a0e600dc83e4abd9e5e1b7449286351b821aea552d119269e25f2540cf35035126ae804874920052236209888d174624ec14289aa94bf1f9c321866a8c930cb456a864893f3053426a49ef9f72091c5639472934f1adc35d84a108a1248e2668fb9216a091ca5a84510dde2486941836291e70cdc6de48cd8112021c55248cb89c20f840d448bb9aa2242c32248b3948e28a46a48a3e90c7128c6a848398fb21df2345c68b05461b2463940c98a461f9c3c0858711e6341424084fb01922b2239fca6f0e7e290a2f1c3f11a9215c42b985e312fa24bc65488c11035178e5608f57104e32a474e85bd0bc51a8e91e8a1887eb0ce429386a3117506a6348863481fb28643c991db1166218c28d851d0a4203f44d781a91352267465d8919122e239c5bf90030f36015c1b6894709f103f6510851b0a42147443188b301fa1e4c8ed8a270972168c8af8919122e239c4668b7f11f61e6c3cb911904b61b1c1b6853b0a6e04141e483f509723abc8018057128e26c401080130d16236c21a8487087d1d2602b883881fb03f44ce93ed146626e4a54868b200903f63c991db09c2238c4748b4f11ce2d0c467891712fa03f43cd879704b61d244e58fa114f51d263a485a325d922ce28e8a1a90c7147428d84d11b8d213e3f88f7a90730db44a344af8e161ada1e5c3791e7e212a13dc59f0b5249e2059c2b7252a1a1c3b5896717462dfc26e8cf1227e3ce435f86c10d8e287405981110aca0b5c9528a1881670adc94a876b12ca2fa44b688cf12ce22945d1881b103e21dc41d886307960f1c13d80b31e3d0f2e15b92950ed6259c5d182d305ae0c7c0d0817b1e3d0f1e0368001095d09ee15b9295064209ec16887f702f62a72059c40b07960f1c0598432905f1e9c65a8bc08ff31e3437f85b71a611f8666f919d0eb11f56331830d0e4e4a42378c3f90c75194e2cf8e932055133e2ac89f8873b009c378916c853f1f3c3e883b31c6107d681c829e818742c4838409d8992060c28e8c030fce0ce404e94311bb22ccc00c80c3017a134c93981ad05c64c0470f40c39bb21474a1892b901d24f7c93981ad048e030c70d84cf0e5502760c181f5073a246c95c851d01d210f4390871f0ca6027401c443da4e6091c21e8e2a873b07d475181832572199428e8c030fce2884074839d26f6476c5408a6d14ea023452b860b0abe432a0fac1832572199428e8c030fce0ce451080e913fe125c0fa86a5073a1f5466182bd0fc22a045368a750d8220e23f0c1f50a3a060c60187e726f51f56610927283eb03a4513818325721a6400c891b01d2147460187e7092e27fc3328339144228744db89e9144a285436083f10fc2239c44b81f50faa39da3f0ca2512fa1e5c268849483eb28541f8892f11ce225c78e81f523461f5604284d101a21254655475fa44227fa3a9c7e71d95121608c80508307179c06240e983061f843a9949d01d22cc4508882f0ebe109c6f091bf09091d4e0c180e90fc22cc4508882f0ebe297c2138217237e40e445945cb8dfa31f2242d039090a00e20c1c1830ea6060c07487e10fa60a6c5fb8abd090b00d4427426f85364d1a0c1c7e10a2228743ea87e101d2172c5d5826f13f601244f787f913da060c4cb8781066e26cc00993fd0cca248c4ff85e727361a944fa87cf0e5a182c209859d194e140469a82c5058623c447a892d119e31b463584350ff6121446f84ba84df1f8413785ca8fab172c3f080e90f020cdc5d58183124628743ea939b143d1f564ff82bd0c7e535a2e5d39b143e274450e87e101d24ff446589a72736248c5b086a123561f542e589ff0c164a544f4899b124223dc6848a168fab1f5410b88b296c328743f080e90f020c3c9fe89a72736248c024860b0d4a04dc512896313fe22fc4438957136d269e3f089231196358a491c7d10f9e0ecc81c4909a51a533c6b240c98192248a3fcc791105e27fa074d39b01d119264949085009e496c85b40e9905e27fc28e85230a5201242f380e9147628a44cf8a4127ae232c4f6864913aa0c4c7aa8067148e22643fc8c349133182c1f88b611279192628e80e9105e232c9b389ff27ae2904294899f0a4628a40248a3b0ebe0e643f085e71132291c09b94bd0c92290c61a8c2f0d7e20e244cd36713da27fc9eb8a410abe31bc61a8c8b1376004c33c8317038a421c3a188951132184c5a7880f19660824128820a91971f8452f40e98fc2297c07447f98a461f843fc40e981d227a23fcce670cd503a60748a1e8cd70bf483240e9882614a40748c65133503a63af80e90a3a14a41cc87e111f222744cd8df51a3a322c4e840e9943a148c29480490cd604dc4658b4f01d227ac4f789fb07e2438a074c5230a5219ac3f080e90c162e943fc40e9809228c44d383f101d2232e47887f997ee16742f2466b8cd6287a074ca31169e1384630855301d242544ee466b809214742948523105e) (q (ReplayFast.packedGroup 6 0x1964a3a8df712b9125624a8805a63a352a394c5fd1d464e7a257c6990e3a0f1c0248a2514321a6402480e90e3a196c0eb9273095e17141e38e9f06764f2451087291bd6196406c80f90d7e285c20387890f2e25f45f5904914351ca60248e9f0e3a1964203883d100a1c7432c840700921ca45168a2b0b3e2052394c71d0cb2101c024884f1cd60fc427088e9119e1ca2427c50115ae2fac9618a0e907b3a7c5238263146e459456b480594761e2445944af8092286438e8bbf095e27a237acb7f11f614dc21c8dad0d7e03e2257c99b0d321c741e3865b03ae49cc0df8659080e03a40248a1b142e1a8c2cf8fe5095e2fac4e889191b6a1e8a257c59f1b850f1e32c886311750dce0138e8e86ab1b0452c43278ae2398216bc7e90b1907d63f18c3f1ade1c640fa400f801e00a2152d143034a3ee213fc01907e9093e36a84ae84633cbc91386dd0c6a4da423493171af6507a0fec1fd0dba18d47978071282e35f20fecf2f157a264c0c38ad0820f09846bc40e5a4e60f74210849d124e1bd205ad0a5054902ce39b8f911155025e31b806d834e3ee202cc101109d00ae59c8c9c80372dfc3c5801b03e201b487e802a803731945bf878b06e61e6c5d182c71c7e006c02c406d96fe1e2c1b9879b03e200ac2b28a9a80b3372c015c78b056e00ac5bf83730f3644fc2328c6a803700ac5bf913f04b21e2c1b9879b08ca006c5d1945f063e372c084402b97460adc1b982d700362dfc3c5913f0f361194088802b0c2e04245d182b706e60b5c5bf878b0f36044489f8d5701661e14452824f1ee20d6409c803f00da157c9fc80e510aa227c04b8a7f073e016204bcba3056e0dcc16b8b7f0f161e6c08888a5227e093c1ac803f1ee204e4036855f01ca214c05a8d5701660b1c71f809709ba1e2c3c98a27092a134465f8f41142e3d2c50f4097862a27a2036cba3056e0dcc3c588a50056355c18782c718ca0c5471f89e9012e285202cc1fd064d00ae5d182b706e60b5c5bf878b0f36044489f84651aae1e1447e802b064201645348dfb207900ae3c582b711fa2dfc89f8ba306e60b5c3cd811108ca02d46ab801b01661e1445282c7005629a4536810926a6093c7b88e3f197e0d64532803f0c261844400880510ae20f443f8bdd201201b2015cb7f0f160dcc3cd8111227e119445282b70e661854403882310ae20f443f83c7120e157c01540b58036288204bcfb9034e2a04969401b81661e144528ba316fe1e2c1b982b7227e1e6c79c84650462137408385330aca006c6ab82d71572201c411883d10fe0f1c19080b514fe314c52281151e822caa00dc10716fe0dcc059872d0f163ce43cd913f08ca15944118865056e23f404b801b144d041e11884dd16fe1e2c1b980b30f3644fc2328f3917460b1c13f810703e20c7c7668dcb0bce15d2083c27f18fa2dfc89f86c10f160dcc3cd8f39114a041a13fc785046213747b48a5284632dfc3c2823101661cb451a8ac110ee21443c590fd14fe31cc1b9913f114a2e8c15b801b04fe0b5c030802b11fa2f741aa423198e62dfc059872d227e1b043c58f3906e61e6c4528c7d152228e400d810784fe041c968823102ee3ff443d427f96fe44fc3c5837304fe1e6a548cc7d16fe44fc360878b06e61e6c2328f39114a2e8c15b90fd1582208c428887710ca08c401582d3063e06840008177152100ae5bf878b21fa44fc45282b700c223f40728139005531f65bf878b06e602cc3cd913f08ca3ce44528ba3056e0b1c6ab82d7061e0c840888e3f100e208c40f8857107a21fc1e3806111fa00ac1cc8bdd2616364c8128a7497bb0e841d18dcd294100aea028bdd00563732639cb7f0f160dcc3c280b30e5a1e6c89f84651e7222945d182b70a6640242b294011472201c411883d10fe006c6398d5705ae0c841e34c7396fe1e2c1b9879b0aca44fc13fc465056e31aa118c78b06e60adc1aa92d104fe3dba059cb7f04620124632878b06e61e6c3c98a21092a13240598a1698d72c8447e4c658f0a288a629c4c9280130f65198bff8d8228ba118cb7f0f160dcc89f86bf167a1f8c45282b70e1a1adc1188bff28c20d4a5ffc3730f162cf45bf913f0d7e1c343cd80490f2612542e785d126da3ee25f9c60b147d2cf60248b7f0f160dcc3c98b3d14961a8c3cd4b3d96fe0dcc1a28b3d14352c8612c9277012d295e3508e328c3f2c840788b7f06e6187c52b90091471187e5908b7f0f2603a430f4b21809203c4513490b97e6242a540c231031634941a9478581e22dfc3c583730f26289c5ff879b01d24972078ca8101e21e142918ba316fe288489f86c10d7e2874590830f1b7a0642590c2c71642063c31b869f272d2a06078878515021ea450e4a818f0a03c45a68a1f0f160adc72d47a98a462842189c313213a3832015c02b01c91e165bf87930f160dcc3cd91b701e330f405587b717462dfc5a783730f260adc16383450f522854540937f14421a543f58c530f0a0c3c169895700ce26dc078899a98a714a47b2899a950302ac31f8b7f068a287476d913f0d7e2a0261ecb7f0f261254678461f9d3e33c2078c0f114421b046c540978c3e025a61ac56517092b668a890191d8516863b58967169e2b6468b8faf181112c625885a10bdd30be25c80f78ed62cfc39e4083810603da3fec60f058622fa26fc6dd165a) (ReplayFast.packedGroup 6 0x19c7a6888f136e351444c8a1e8ebf03a451387e7026e14a4a4a809d12d2288468f8781061e297c3af89351432337c4f489b713a2285c15a819b0b663f143a9836d13fe47846ab888716862ab445f87c5245e1c0437f8091011e391249ac7e70a52525409b857b228e320449a8d73155605a430186090b86130a52fc7e70a52347c52f475f8fce03a409b8b57292a289c8d589db0ea61d7a405c60b10152fe67b98dfa975b07549084b059a8a02aa570cae124811f3e5fc8e768e2701fca09435785220d5a236c0e902a61f3a136c04904da31dc17385d9024a0ec48aa8b8b03d2014467a426da272176c3d887c90d7a1adc236826c8bb7061c0f445d9809231dc1738125260251c41ca90ad0e4609848ab86ba8a1f1f7c34a8713175a33c458285d90bb6143c3304cf18fbe2e1a66dc00d08364a8a493d3d30edd1d4666d87d681b31a4438e8da70ea23a546918deb01b21ad449386bd2466477478b81e699d7046c0284485928e0ec45de84851715339e34c87df066248dc0ee885b2702005c0638bbf0f920c2a671c44924891f3e3e987cf076a1c6433f42ef99e624dc1778bc296b74aac20986f717861adc0df8b5a983f520c52d4b639e7a41fa278c1ab00ae13c431d87b3031e0db460f876c8477163c6bd857f1592483411d487b863e21ea523ca47147e290c5439119279521ee341819b16c50c7618e887a8e6b1c0439a4ce1865a1fac0f28cd1292a453a102c19b056a0c44168891f17461b341024cdf944e476c3a98e38913f2c4c5b747498dfe2a8a372c07119463ee4372833783c6091c888428b8e921e6a07ec0fd264507061d28f50834736dc40e40738346070400b889f00e6342a134c69f095e08de0678096845f14844a184c90c6508ae4928236815b02b449141c183661a7c19b822b045e0a2c134907b18ee070266ec28d1ac1054e1d890cd28b6054c0a78eb297af3ffc5fb8bd6997b1a44485cd01121632825ebcbd70f9e32f43e948738c8621ca66dc0370066177a66cc05b20cd049e0938b068ab7156c31b4b598fbe52da39fcb590e7d334629187eb175532f6a5c8cbc999301d4a5291c6998b2c34858906c9987091c7dc4c9d86723272639cc73087d32f69c183c0996b3224413454d8a9a3ee2659c7dd13ad32ae1d893771779327603d8c8e992f01ec1958c8fa4aa3ee263ecad51f712fbe38f86bc949b00dc019924292ab29345f789f28cff177c01c932f0fa506ae27d8d7b03563ee2336c66d0cfe2552336c9c50cda29ba639c8d5154531ae7dc84c903c6448a632c07b066a06cc1734c53a5d243448e884c0989f30fc7dc46798cf229025efc1ad17bd30fe0eb902889ef06cc851833716a613dc1734c218d3a2fce19491ec97bb0754a1c4a618df225b44b289531686429439b4197832e0de48374a51822615d24c9d20719ad0c5e1848307037e0c5a243c559143e274415a808b1fca121c73f88f10c161be45bf88fb0789121e73c88fd11ba0e9c478891713123f944c943cd91f62dfc74f87970f3614ec29b86c90d8e04141e684871f05293e5138e3509ea262c5f58a17131e247451093a1292e293c2aa8eba949f314452749a19002215a4a8c1370f2629bc3058bc890e73adc34f866a90e336e4518464197e6290218bc39914a1082e530887284133524532410b838a004c18b88e710e224e4104820b039209446594065862e25444be898b179a1e6c55489a1021601943204bcb91fe25f44c5853b0a6e38348ae40bd8dee02f25e4ca67026e29aa59cc3f11636189412c939492d728847088a1f0df2285c50c89b70b6625aa103c207206929469ac91128bd72a1c2d985eb14a12bce50d827b142d2b5e4c78acd923a1e8a317c62f0f2d2a9e340868d13812a4685a846b16652a063ad927f056129fe1848acd060921863868bd710c22f22534c41327a20c643b84a53964a1ec4a4e8acc94972c943d883b90151291635e849f282528ee33b8a6e9457493c0144a0fa8a60b924d0c79b1ad23d824b1c9630f35264e9158d411f35241e00691e291d73bdc90148bb8aaa2daa058c7870161115e2af87870d82115a459c6df088e4da2455c68718e9227e348944090f7019c204484f8fa21f3c8df8e308ddb0cbc61045a791d60cdc1c840bd8fd602f48f78755097a41f435a43c58f1215646d6879b0a6e14ec12d8459020a0422178c3c91c810a6e5f48503011e2d0c5cb87c124560bc476f42299452155451e414b92220f0414d86ec81df0ed41b1823f06ca039c01484531b4603bc1e288630296204c6d38049025a2aac35a87ad0dee1c343ec87dd10f6227c2a98d7b08ea21dc939876b12de24741148a5b14de293c75d8a408453285443b8da324e61dac4b28be912ce2d3c1b1823f06ca035c27084e300ae08a480682e50b4e213c18683291ff1213e1a081b307e22f2a2d3c05705ca4c1c87c81b884531dac4b38b4f09c625945f4896d127623ec45580af109e08a451e89f114ba231452542299432285c2d388b30b3e40ac29c8f73012608a421f48ab8ed6259c5a788ab09c522ce2cf85a70a763dcc55387610c9922ae57989d1189e26844d48a71133d227e0738f8a90f70ed41b280e715561eb43ec8a2290ef199431a8a8290c7091c11f80ef01ce111c0144853806600d449083c2909f0c34183832f1ff120f68c98a24902b)))) (q (q (ReplayFast.packedGroup 6 0x339c1178981123a04bc02c87df1442286c09c891b15e615a465d416b8fae0162097c13900b205ac28b84dd00b204e40b5826d1a8a01241a78f17025d0d3e3939251236649d2136c34f23661c9c136434f865a35145c587b107223392136c7e524e508be0248a190f1203649f0416b827201640248a190f12286c2b4816b20121e5c1b686bf045e526c63b848520e645ba117ca1b0ad2016409c816b045e012450c87890f2e1afc804836d144209b461c91190662212450e89251e6508be0248a190f121e5c35f8c0c82d7137409c805902d6288434a852d1a9d05ae50d8569130224745798cba8273137409c816b045e14b2136c049201230e41b683b111522ef2117c13915e601640248a19143615a41a783cd091608bca2a88f116fe09b2245c56916da32ea1e6c13915e601640248a190f12286c2b484dd0f260db41e687df144232ec48c891716e223ec02b853b128e035c5de936a879b0d3c09c8af300b2012450c8789143615a426e87930916288465d8919122e2fac49c8b7116fe515487083cd231e096c2808e110fce05fc520448b8e5a08bc50e434f82722bcc02c804914321e2450d856915ce238c47388bd12fa14ec88c8a2101c627fc136834d18de287a136c049200e2862117c33314421f7c782416b84da016409c816b15e6012450c8789143615a41b6834f045e4dac50e8bbd01ae14ec45e8a2112ee4462117c36d009228641178c76869f01645798a1b0ad2122c48b834e89170db40248a190f122dfc47d87970a6e14ec35f843901ae2ef49b58bd318ee18c4311434f95e6286c2b487a285171404739918c84db01640248a19143615a409c8af302d624d4804422f831e09b20b5c05901c601643ef8bab009213743c98a071cb2166a09cc059009208bc0b58139140e1f7c0718bab025d09b65108a1d154a287a09cc0590272012450c878907a2286a0b5c22f027201643c9828b0fbe1de41a7816b04da14242ea43d18ad2464c510416b93a205ac98e88c2869f016414587790fbe08bc00b8775192249ca097c471025d0a2e588805882d701640248a190f12286c2b484dd02d6239c4be90e0845f137431981538dda49ca09cc22f00b21e4c2f6832d072104be26e879309fd038e3ef81531ffd016602c80e309ba04bc50c80ab1d4604044ff8b051d9904be02c872d1436289c3c984dd092e15a429985a3025e0d1409c8b43117a1f043de922b1b9e14dc29d848b01c20d3c55188bf07a2465430987fa8273038c50d879309ba125c2b488e312ee1e6c4658c38825f286c51385a301c60bb43c984dd092e15a407e88e312ee1e6c1b6812f09562742097ca1b0ad2289c4bb8d4b0f26137424b879b04b6245447185a300b21cb47578dd7105a12242f88989026a39ba07ecb43117a1f043de922b0a6e14ec09c848b116d016650d879309ba125c2b480fd15e60a2c0558a19092204bc4b4898900b22dfc47d879b186214ea4b4c0fd15e60a2c26e8a270f26125c27a4935959a2602248ca1b0ad2289c3c984dd092e03f4579828b07322b5c97c405989ba016450d8793092e15a44ff8ecd0d3e439a145c28b1436289c34880fd15e615a45108add10090a2e26e80e301fa1e4c3f88e6d0ef9016626e8793051601640718a1b0f26137424b85690922262c4c488e716fe1e6c465c36d09572bbc4a3449181fa13743c9828b01c60cb45798a1b144e125c24887c10f7a0e6437b8b8b0f622d840f18ad11d7a28642ee844b083612a474a84ab15b6457a248c32d0f822b54296839916f2012c5c5428b81c603f45798a1b144e1e4c26e84970ad20a2c2488a20851713740558af301c6286c3c984970ad2262c4c48b7116fe0a2a248d2f90f7a0e6437c8b8b1482021477a8cba825f1e4c5438569092234fc6528d5281fb038c50d8a270f26137424b8569025e232c0558a190b4603f40398d9e81fb02ac3c980fc9197038c09787931a8a134407e412f89f2038e26e812f01c6040e6888a1881c7286c2b48a2701c626245bf85a311f6263c48e812f0c2e24d2071ca1b144e168c09787930ad225a407184e107c247bc97a8a2681c7286c09789690ad2038c35f88ca81c7289c2d1879309ba125c3e085691b5a25dc4c088bd123a14ec09c8a5e807f00fc08180e294bf18fc51385a3197646524b4ca270b461e4c26e84970ad2238c47388bd12fa228e4518d4a926b32ec1e248a38d7e14dc21c87bd0dee1ad2445cae713e512462b483ce825f287450d856909ba1e4c24b8d491436289c26e812f14323a8c8f08793092e24d43e08af3273e15a44b48977114625f444589ff015627a4510869502024dac76689d109224854993412f926a289c3c984dd092e15a42d18a1d15ce238c5a788e7117a245c4be853b0be2352c3cd812f04b64bb249ac56913122dfc4b48935143125a63c984dd092e1e6c0558ea326d604049f049358f26137424b8569144e26245bf879b1a96096c4c7891d11f6262c47385a30a6e14ec22c810515ce32ec08448998c160de44f489b7056a0c44621488f852207a2443c6c11316262449788e717d62dfc31284e517f22b023afc75f14b51f9e5a78b7f11f620b4270879b07c6043c40f881b0ffe0e4c001475f9a2628f23a9c11f02e112065128753144a1f9c2e9875f13a2266c0748a2713fe1e3c3f38fc51ae61204a168a15143a) (q (ReplayFast.packedGroup 6 0x1faca4a8c9509ba07ac19691cf0152012a0f5c00701d203140f287eb09ba02ac50c855f292a289c50e83f109c2238c5f48a548327001c06281e50fd6325405c84dd01562864a4a877b025e25f4804836d143a511c5ae412f9432157c00380e9025e289a0c1d1e11a3904e62af91bb12fa04be4738beb09c20fc40ff40fd8d6e46743ad40d382ce026c06940c5818a28744e8813901fa001c3f590bf025e533209cc00701d2289c26e813903063a8c9d341839432157c09c812f018a1e4c26e800701d2125c51381830abe276c6a489de830713743c988c3092a35244be8f87134904e607e80c5000e03a451387931a8a4dea097c0fd018a1e4c26e800701d2125c5138529293a1fac510809d025e2c1442d8a191b42157c6898208825f001c07e949d0fd6027451080c501d2289c09c93a681fb137400380e9144e03f43f5812f189614740f58a1901561a54746870b184e0cf410a84d724ad04be00380fd0fd61cb44e880c50f2613740748497144e14a4a0190bd015602e450f8a1d1432182c2af88990f3625f41f882cc81fb2744062879309ba001c0748a27144203f4294809d03063a8c50c8495025e25dc19d8b431fda17ac97a4183800e03144e880fd013a14a43c984dd01d2125c51389ff0326187c19d89891fda383c05585ea81fb001c07484dd1442289c436818301563a8c4ff8d6323c2187c44a898903da0bd455480fd032107b64f989970d82019c8ba41838f26137400380e9144e286424a855f12fa239c67c40fd8dee06fc02f40c581fa03140f98a190abe1e4c26e800701d2125c51383bb03da060c5088529041616cc2f288f117d62dfc47d898b1145082e0c18007142214a426e80c503e628641dd81ed13aa27b44dd8a41133e0ad40e286790415060e06281f314320eec0c18a168777001c0748a271bfa07aa0c1c0c503e613740f68a211432001c07483bb144d031600380e9018a1a4407e869b03e6286451383cd144103f60c18006818b001c2f380c5000e361417681f3143203a451380fd231e1fac5109209079b285c1ddcd13143d03f60f9847113a228642af879309ba001c0748497144e0eec4cd8a170b66315c07e88e2877713743c9834509fd07ce26e8d1083db1a4449f41eb93a2266c2af8a17193227a20c9c40313fd04e600380e9144e13747518a190abe1e4c24b880512ee2d0c45e8a170b6640bc83f85370a760e6437b843901ae1ad41b293f7072d04be50b8a1d0b66115c4db405983d607b421182991c55001e0c981f3000e04e402c804914321e2450d812f0b4e0f42097c19300b2286c0f98007027204bc0248a190f1213743c983d1084e0eec939800d035a387c012930119260ce417143bba4e6091c77386b7053207b21a7c04d28e509b621c90b484bb368c12389f906d108be3ef8de129961c6a0f9c0590fbe001c26e81f3045e175c34d915a845f07cc5798059000e1f7c09c804914321e2450d856909ba1e4c5fb870d0fa2055438d849f045e1afc36d86d909b6384c662805716e22fd2117cbf70932127c3ef870d0fa2243c35c93cf04ba2a020f9c059000e243c3ef8139025e012450c88c9198e27fc5fb870d049238c43e8839928ae09b44db8a1f0f120714a158742800f27440038193025e016402484dd0f2607cc2eb88c90a420eea0f9c22f000e064c02c80491432286c0f980af0a422884a18826d069e0e4618889b6869f1e242b4834f1bae133c6b489b7157212e442e839109c2138c1f18ab502e649ca1c8c1c5056a238c5a78aad122e2b9489685f7027a057a1a7c2b50f1215a44be897f11ce23744a986110c2626dc416868b156a138a0f9c22f000e04bc02c80491432286c43689e9056a07cc1a7897c83e713743c485691bae1e5c510899b03e61afc36384b90ce2381477988e9031e2c844678e9b0c750d3e50d85691a6d09b609789e8800f09b4003812f00b2012450c8a1b045e28743c485690c160d3c4be911917aa27da1a7c8e711ba0ad444542c1917a14ea136c0590326286c2b487df009228643c48bf70e1a1674718829f109e1f44149936b0d7e1af43cf84391f81001e0c98139025e01640248a190f12286c2b489cd13ba4cb44ed800713be23246b18c6e800f1e242b491190d82199c552897d12fe462c86581791272254c9b882c107d60fcc00387fb0b12236c55185a5087e4e120acc31102b1064e50b8193045f04e450f4193943601640248a19209629c464188f082d7255451f4159856a50543058fbf033623f442c8767117e2bc420b886f11e224dc575889111c60fcc2d587411f5e064a09cc26d00b2012450c8789143604e434a83d0827308bc26e8139025e0164024871d02d6056432d426d845e04e4097805900921374348871d197a03643e5816a845f12bc02c413980b2143c0248a190f12286c09c822f083a107c02c80490e3a504c32d818b24e508be841805882d701243a8865b09b6079a0acc4db253504e634883d0825f016409c816b025e0ec43e585f2825f016409c812f02d608bc5df8139025e246c26e805904da05ac1178af30666012450c8789143615a400c8b610946127c32c90f50eea43844be898111ce247427185f100ae056406a426d80b2328409c422f92360ccc3e384a71d0e1954944416b8272016438e813900b205ac8d98bb700b204e450d85690fbe) (ReplayFast.packedGroup 6 0x1e1c5cb879d157504be15a87870ede25945568b431d02259c5d18b7f11fa0f2c87e82f905ee04bc4cf879d1faa10ec02e412f8ede25bc426896717460ad4033937d16d602ec0fb812e83db49ec8de41eb860624ca0f2c6bb0d6e4e0c2509172835725bc48e80c31e1222da0c9c60b17860a140e641338ac604ca0c1c3e11f3d05ee3ec8b0282b71e1c48c897d1316117a0a2c3b5076600e438c86d715fa127c35c835d0f5904e618791ed1f4904ce3c488ff12fa391a097c5730ae22e8c5a784e505aa0b4c5c8817b06f23ff440f410b849e1c2c3f0410386463be2071c7251c61034e3ec8872818b0ad41f34079971201e40d540c392de24744b28b430e95019603280c5143101960328a270f0e017c0038a150186146c50b8af30a4e266c50f8a1b058e412c5028487291a3d2c4788beb02b61e144c5922b116d01960038a150186146c50b805f15e6149c0328a1f14360b1c02487df14321e2482580d311e2287459e869b13fe1dfc23682690679030e0328007142a030c0248a190f12175c50e8bf70b3a1324069ca1f0c16285c2098fbf194e27a415b80e313fd030e06189b700ca1cb450f805f14361e4c5138787018a286435185a30172285c8258a05291a23c447a8beb02662dfc47d893b1232133c3cd83c5268212b2062c0071dad030e0038a151f2e001c50a805f0f2601943508d4f130a27a451387871eda266c50d82c70b46121c74c40658f26017c50d8065144e01243518a191442287c05c8af319da285a05cc0070b1501965108007142a287c02f8a1b153e3a6202fc2c70f2603a4513804b0a46019405c937b1286017a05cc06501d2289c50f804b0a46179c39687a90fd642fc50e87811d0626dc05c830f0026182c26484cb1f72285c50c85b3082622346e48ad312ae23d449589ff048e24ec5ad406581d2289c50f804b0f0e27a403289b70622030c39687a9143a182c102837918bd030e4f48065136e0c4450f81c5056a03a4513804b0f0e0b1c3c9937b1d42064465c89ff0732132c0678fb9013b091c6d186ef16650196025852301d2289c3c9905d26f61a7c11b405f832227fc26580ac80972854003c05f1c12019450e855f00961e4c26e800701d2125c9e3405f80ca012c062800701d2289c02f832d013a290c51f80c30d8219f41f88a192376157c4be892f11ce3c7481084e6813b031402f832d00ca001c26e80d307320c1c0428103013a2862081c00701d2289c81a810b11e1034e02f800701d2289c0618a19205e042c4c440c380be0194062800709ba02760558ea3160a006419680e900e6192429480d280e7052c56881e30f61017e03280c509ba001c039805f0a520ce43c18665013a02ac7f689e90f26137400380e9092e3a8c4ff91e1142e289c50e86c1136e0fc46a481150e6a15cc2b880c306ea206c4138d890b7a221a061c547114e16f40cc8aba813b28642af800701d21e4c26e84971079017e039800701d201943c984dd092e017c50c855f1079017e26e8ea313fe01cc00380e900ca1e4c24b8a27143a266c50b86c10cfa0fc408a805f0e52262c4c48ca916fe2b0202fc065143a19f43608a1709ba3a8c4ff80ab00961e4c00380e9092e289c37b870100be178c4db405f8d32017c671881480e7012c5104065818a04bc032869109ba36a493984dd020604bc03286910185019606284dd009601cc00380e9144e02ac7088a1900ca288404e896b13ea344c4f6412f818a1374025800701d2289c0978dd91442027405583cd143104be062832d0f261374025800701d204bc34894c3028a286409c8a16828b0cb48b38ad08273031419686910f26137400380e9092e289c2af810b0b66439c47887c1206240d2097c04b144213740558a19018a0cb48b3800701d2289c93983cc821703145a78b7f1355019626e80ab1432157c3c980c5009601cc163800701d2125c51389b7133627a450f8ea11442004c08580648187001c07484dd018a36a43c9804b00e6125c513855f21ce1ca437b8d2303ce0a5c1488d97017b478417d404b818a1e4c26e800701d2125c51387eb03ca02ac50c855f0096284434d851d199e439c05e8728809707b400380c50fd6525464a81e509ba030c28e812f19c20cb42ed8b2514a6012a097c00701d203140f2851d09ba02ac50c87eb292a3254513879302721afc0c98145025e060a0a2c02710f904be64a84dd092e289c85883c3227208fc99082b100ae1d5c8d686f711c62d0c39440c3800e03143f58bab025e12fc0f684bd007204b40f580c5000e079407484dd015628642af87eb292a32543c98497018627fc0a28989143a2b7c4f44145800e03a48f0879309ba125c5138b9d273e031400381e501d2289c0a28705143d05160a2872d105620244a58707018a001c0f280e909ba02ac50c855f0f26125c50e89e90c1631e20a2c0c5000e079407484dd015628643f59495192a1e4c24b8a2712fa262c8dd900906da096c83889ff23c2287c50e939f06ee2e743658705157504be0f6812f018a001c0f280e90fd62eac26e80ab1432525464a8a27028a04e435f80fc825f031400381e501d21fac5d5877d09ba02aca4a8793092e289c37b8747028a1ca4097898a828b07cc01a85cd0c0e05140ffc4d3275107ce01c85c9184907b6019920b03da00cc01b8b5483db00cc01b8007018a))) (q (q (ReplayFast.packedGroup 6 0x62c0ea8f27013202dc74881e513122b2c47d8da328e60c0c17f80d70a8210e435e86f7143e0c5c50e40b7944a04dc3368bc914ca19cc4e04099810228940f1813700aa033c7dc824703c9020604c8793144e02dc9bd879300aa059449180550102289c50c878d0d7e02b44bb8b43099201545138af304bb3a447dc416580aa0cb40b286d9042b42c42e0416580aa330ca5a928306762e2a05bc0990f26015406789231f722f7c0b2409980aa057402a80990d2a3eec59b40ad9b5a286a04cc09901021e4c02a832d016e1fc472e8b7d18f9020604080ad143a01540aec69118d502b602a85230f2605744a180ad00aa148c508816580aa033c6618fb903ca25d20aec0811439031e0b2872a81331e4c02a8ca327ee3ee41cb825c810301545138a1901021fac51082ab09920154291885b0d82289c50b85b31f72078c04c89d118fa1ec42fc8b348133078c30b8055058e328c7f792108103185c02a85230f26289c3c08bab0efa0c3c19889d10cca26dc02f819b169a2884360815d06da3ee46518da328e64fdc4fc405589463a8c25580c70102136c02a8793090204dc7518a1901320e641d88215144e38d40918bed1e324b7204cc13701321e4c24080711d4619145138e3505660e1c18283331e322ada1c3c09906f207a2159ca1902461e3473f87bd010a262c183830d17d60ccc0df9455156e20bc50f40559d4612ac26d808100aa031c3c98481026e026437b816503d208541868305066614b441c80532706471a10ac793090204dc7518a1907320ec45138e350f86048c4c58bed17d64b74a2a94972742011c50f4165875a0852040c055018e12ac04082b302ca289a159c71d078d05963c984811d46136c0388137013228643db8e350bba048c0b282291d8a0acc19983870aaa28521c3c9d9145a26fc7a689a285670e1c18342298f46286a0b2c78d123224545f58b431b922c5c3de4123948628f451f8a2904523b92040cea30956015450c8399075e0ec462d8a270e3e19642038bed142d01560638ea309561e4c2408071026e026450c82b309b6006402a8c0301020ccc25683af075a0ec401c8a270bba1c7c1c384a5171e048c0b244ad98060c1425486550949020625580c705660154601879309023a8c0388099143214b49da878101023284513878d0952129437b8655208e39fa254cde9171d12965648acb16021ad21eec3dd0cae014c18640819d461e4c2408a1907320ebc1d683b105fe00e45138e350e3e40bc690866280ab026400c8ea309b61e4c2408071026e28643ec87770eea289c71a85dd0f1a0e1c18483070caa195c1cc83af175e37142ab93b5010205bc817898911f601545558ddd005101560128389098e12a421c83df0a6e01542a9812a870f014c1ee83df070e026c7d48fa706061ad45b086e326310e1e042878d276a414c8e38e7f02a21bdc1b28acb0d690ace09b80c701321a920ddc555143506c6a5a8acb06d1031e2558793090201c404c8ea309b621cc55e86dd0eee1a447fc830900a60f7c1ec8fb281330cc43a684a30f2604dc03884810d0a300c252877501320f5c90a8017018e3e2c3d980231fa606ea063c38720f606ea04cc4a30f2612043428d45092e3a8c71a8c03094a1dd450a8a2700e204dc3a683310a5a026418384ad036248c431a40998f26031c93181d50606377c15981bb03620262252c4a30f2612043428d45092e28547518a27026e0cc450c8dbd0f0619942558e35095a0214252875f14b912963c98481026e28642aa8d3f097e0e6418281bf094a254439f8a42894b155425244bf8aaa1e3497c8b2b176512b650c878d0662323418381bf07324be44c58beb28aa525c2aa8a21224234fa255c07109f1128e0258a248943128451381370f26120429984a3099238d4750878d143e35b43de44a39a8a1b92250c553092f1f646014495a14e1aec35b83c30942248212cc6810ec23ebc7318c5507e2437c5738259273a066c76c86d1103212e4a1b4491861244bc85c448b9e4a42a2243ce2b1b2e1b541e886b5001e0d92242c6b70d6a469c954439d9bd61a741ce4483813e49cc6c69285190911e686d90d4841b1a2410644718c42418a028c32b076247245de8051060d11b63d9847906c5051638687db028a1f4221bce29174d107e38f841f1c0219640df866511b10b661f8860b0cd23e7425c90df15f2259c4b6819b033a233c899843705b23b6445c445f874a43a201ec03d0ff5115e9398247296910ee4248f17048a38c211dc5910475108e55587a5243d107612390ba829f368c67a814f0236135220bc76f12ce2e8c5bf90550336206c4a28dfb255d10160f1927288070e1493981e3048e380449043e7827a050428143cd8df225945a1896d12764eac1e643d1a1620fec412863a879b1be45468413158a502c32843c5904e40cc4f043bba1d63ee21d9c7e310c10de61228d9686d70cac5c9804d20190cee4908ceb06d50bdea0889a685a70ad4740400f848a08fc4318039088a112c00742cd9ef2231a15fcab908090ac62b48d2b12c50a663b5896716fe2d3c28c888506da063ca1942958c1611743b44291a0721fd211bd129057e0bd210ac29505323f9c1b18ceb0619082e400885e841325945f4896d12a63d242418d771111081604882f7028201720fbc4e5272601aa0f9c76f12ca) (ReplayFast.packedGroup 6 0x1960248a190022286c4db8a1f13a2285c032904b144a23d409b87d9119e288472e8e0b1335032600880551379022609b806d8172289202fca1b002312040038a1500aa27fc0748a270a46017c5a687eb14ae1df43c0830f00da334419c91e10992020c44b898b1c6e16740088c2c810701544ff89e9057a422473b8f01142d01b602f8481169a032202fce9909021e4c0748a270a46022402f88f321464dea02fc0890a4603a4513848100aa27fc036805f1a8a3fb42e289e923c2358c18784cb010501b6044852301d2289c240805513fe250c8a289e923c2358c436806d01072864817898b1312225c0788ae9132901b60368082811328842658a190112148c0748a271d3226dc30b805513fe16cc9cb8c9d1336344c6878edb17a627a2044c0e9144e120402a89ff099230a406b8a21142e26dc50e8b510d824e5c39a889f1336004c7cb85b31a1e27a4196808915aa0e644948b8b00ae0214103408980aa27fc240878b01d2289c08a85b317da2cac20580870112233455180cf1e6e0b0c8cb40d78a460c3c3c186a5099201544ff80e9144e4e5c44f8c7d0491033e240805513fe1e2c0748a270dfe132c50c8b2b205e23344c582c30c1e237202fc4810f2603a402f919e8193017c4e840c781d201545fb870d099208ba053c55b17f629340f3409d9fca266a040c987067a43ca02ac0550102120204cc6bf08721e8202ac055144a020600380991429015602a808124e5015604c8ea314320154038c1bb1429015606780991d46029c09b8a1900aa01c434287b318062b243ec8a270f1a031c39484f50dee027435a40c7931e2474114409d8d321e3421c8447088a14dc47d89890e5210846d24071814e02647518071013a1f6450f8eb901f1027604c8ea31432289c3c6805500e2029c0408a15142e287c82d80c711e226246e48729080e1bdc04e40c7969e13841f081a928b101c606780991d46029c038805513a204dc06387d90f5a0db406440cf81323a8c2ce8e351aa21f6458c40c9826e031c3ec80c91429031e31f80c6819304dc4398a21143a27a415a8ae3015e285c50d89b702b20714188891f1e5a25ec68d86c5084a245c7d640a780aa27a404c813700e2029c601808115962aac93986dd0d0a047475184a91e560da435780c91606287c1cc86bf143a274438789b681933a8c02a80c8814f1f645658055014e1abc8fc40a7810249cc3ec86dd026e02647518055014e00dc06440a78dba020404c80a7048a1f6409b8ea300aa49cc064ca27143238d4063809d080e048c6e4874f11e9031e50c8a270f1a293a053c0991d46504c1ef86bc813b3f7432c408181323a8c02a800d048e02745658aab1b4651cc08e80e718061f640408712813b0264751824714322a443d587d9144e52b404c8ea31432091c54887ab0fb2289c3c690b5087252d489b84db00e204dc748898911f628842a080d719ea46fc39580a725e60a7204cc0cf01b21bdc26484cb14323ee46d18cf50236035c064809d01322aac5138f27216a1e342fe84391f46262204ec0cf1f72132c04e80c90992289457984cb14321e240678fb919ea368c06b836d029e036437b81170fa6289c323898916fe23ec063826d0a81045e0678fb91b4603242648a2515e6132c50c878919ea035c08d836d01b21bdc08b86bf1bc62ea43f8871d0f3225f44bb8939117a307c883853a822f033c7dc8da3070203242648a2515e6132c50c878919ea046c26a803501ae133402a90b507a210e42a088ff17d6045c29384ed0ef21dd421086f305ce443432f85e5142d045e0678fb919ea035c2658a190f1203242648af3216a10e42a08901130223fc49c8beb1b46046c26a803520fa07941e880d90dee015427d82dd00f60b843c192110e8a195460f86d3223205aa064c0cf1f7233d42658da3023613540a181e5029e148c0648601013a42c423984672169027667a8da30236027206cc0cf1c563ee2067cfb9019e0d8426584cd13f200944d3814d00aa0204a098a4500fe2fdc04c80d8819f0e6402a89e9099628640b28fb9048e51cc26481e5022e2ccc85a9137237e52d423484670dee49f401c8aff028e1bbc513815d026e1e3471a872b0f8a06a44c5889704d2033c0df89d1056a0e4417a42698992003489e41179f7251cc56586bf06da1324123800d02ca132c1cc8397022e44ac57f8723148a2fdc06cd3f7084e09a406c41179f7251cc5658165072e045c37784cb03ca091c006805501d201fc228941314c60abc261815c83cb091c7858a90837b28940d8c06513a105962658a1900e228943c4839900aa3ee42648cc328e60db4858838313de1bdc93e8081028e0ed451387bf1316262449c8b7f11f6031c54890b507a210e4233815d15e614dc2ac89731b761b0452e80a1183d05762918600818f43c45124081957e3fda02ac0550996020204cc7d91639020602a8fb9013202041d880e900aa08ec6d182470b31026604083b1092e02644c18da319ea091c55f811b256e2e2c04ec397013902667dc8054810301547dc8081144a04dc02a809902ba091c24d80c710e9026604c8055010228942408a19144e1e340b284c9066238d41828e912506262447d8247094233340d84165813201540408a25047601c4067d21122f637940de40998102289409b84811432289c3c6805503c6)) (q (ReplayFast.packedGroup 6 0x2874188895f02f62892036ca1f008e18fc0de806513d218fc02a89ff009228643c88047000e00446b187930fb201cc6f080b70cfe533c37b89b710162872025c04b00da287a025c04b144a031c003806502f501b606380491432001c032808900be18fc0418073142e285413d806c80e7012400880d2800f011c008805513fe01cc0038ecc80e7027426483d70945001e04e84c900e618fc003409d80aa27fc26480730c7e02ac50c8791008e01946b18011142a01c40654073943e027406384c900e620a204ec4c9008e019434c84af017228941eb92f310da287450a89d113360fc4033809d11c6139204ec06513d2289c02a89ff16862ab46c7904d0a250196032804709f101960328a15013a287c50b8065013a02ac50c805f011229c45104007942a001c51287d901560044439409d80ca285404e8d45018d02760038a250022035a032c04713a20224510805513fe0364032805f013a012450c80df231e285c3c8904b11ee2874305893c813b03640328d451f2e01544ff8a270f1e022402f85a30139037e02f801100aa27fc0248a190fb228945798559003639a206cc0651a8a287a068c5c5143d028602a89ff009228643ec894114490196050804700ca031a050c0a1018f01544ff8011008e3b32050c05513fe012450c8089008e017c63586910142397451087d9144a15644b08e2d142d0286635801100aa3ee47dd8a7f0eee17ca044c0890d2a02843ef890a814301544ff804700223b3409b8a25000e28540448d45144e04dc51284c9008e004402a89ff15e6274406c8e36811304dc041ca25008e06c2036c05f0aaa01544ff89e9057a1e4473d88ff123214dc29d85ef144212c422a80df143a182c42c8af112760fac2758c72808f01544ff80a113d20af40368089015628643c8805f018e15540658047002e022403680ab0142128c02a89ff14321e440088af70bc219ac3ec8e350105032e50f8c6f1439031e0448a1481430224050832d00da022402380110196031c0398781162214b2063c0ab1432004403880c681970cb40368089008e459c69c8491294a128c57b91c700a5031e02f80ab1432289c2d1805513fe1e4450a83cf06910226264806d143e01b4044813713ae1f6402a89ff144e1e3c0088f27013b35b41a4408989920224023806d00aa032c04e80d1018e0cb45ac80e901ce061c2ec40d1944a012450c806d143e285c0088af300be15646768a20813b289402f8049143215640088af300aa27fc3c5806d1916243c04e40cb89920342044c01101961fc404480cb01a328940088af300da289c163805f143e307450c8559142e412c5f5815a819f412c50b4083944e01548f0824926ea020a065c06d00be00440248a190fbe13245108a1715e604849ec8918813b4f844be898117d6247465d8a1718a229ba023c011008e0fd403d80cf003101ce3ec84a2808f01544ff8047009228643c8806d00be004425181370fb228846638873212a154c039809d0b3a09ec7358bd70c820fc49b38af0813b011c25187d9212a154c0088cc7009221cc03681371442286402f8a1f19da048a039ca311cae52c2023c047193a128c0238c9d142a01544ff805f00da289c0238c9d1a2204dc510878f1432168c1a4898f123a0272023c05513fe289c3c7806d00be01cc60e8a190b46011c4f48e0f1316263c5f5891d019604dc51080d112b6027443840d180f6033e3798fb88197017c513806d183a28642d183390022289457a80070a42149c9d0404780da307450c80110432088402380a1826e128a023c01100be289c2d1805513fe1e3c51083490246262c5f593a128aa15540238d3e80e70ce4036801100aa032c0508c1d019e09fc03984db15563fe4a5290450f61033e51280cf009502860508a25000e2dbc50a40a180aa478403680cb13fe289c3c7801100be04dc13f8a2125f202ac4c78a191c6a247404e80a0819701b495c80890d49028695d8a3080e701dc583406d80da0154050806d026e01cc510409d8aaa32ea039c09d00da01cc02f84d11432032c3ec8a270b4628548e58a1c819702742688a1900be20a420c8a1480e7132404e406d80e601b450b409d942e01ce04e84a300aa01cc050c691046101ce09b8a2100e6286404e805f143a239450a4073813a13f402a8049014203c406584a3067e3514147807300321dd4a31925281970274024810101e22884513805513fe1e3c008805f04f613f471b898916fe032c51287f1000e18bc4c38bfe8197017c13d8049144e01544ff80111c6e26344a9898b17d6027427e80f10202028419f8a9315a203ac26b85010a06100420380851616006461480cb0eea155c068803500ee131413a40cb95a22c2c0758a210022017c3c19123188a369432c92cd18ea1c7c06586bf1e0d03c602480a1144e017c13d805513fe03ec71b898b17d613f402f827b04350286513805f00aa27fc1878339065a27a46c187ce813b132c02a80f100be286408b89e90142047427b869103fa2884090809d1231047608b89e914320154078805f13fe04744eb87d9144e303c04e898a823b045c4f4805513fe28643c880f100be28942ac93e112fa02765f5809c822f015407884fd18f903c65898b22814304dc0508a2481d324a466490b881cf2c945258ae081b3006c4c440d780aa2dea067c01104fd) (ReplayFast.packedGroup 6 0x192025c30f000e38fc4e883211336012c04d92488097001c71f815d13a20c3c190899b02a6012c0ee816513fe364c8be92491f5200e46bf8fc308362c3475e4165868a052c6c9404b83ba012c8aa89ff0ed6259c00d86b11449057671f8007061e2744190899b02ca287c0ae8a211f3a25945f4815315e6054c50b81dd2492021404d8fa71822141a09acf9d198220344b3896512de15bc2b68b7f1686247479c922b026a3cc20aec0071c7e05940ae417582a6285a0b7cad1143105964e88321133638fc003815302c905ae2a88a1882cb19d43b5896517d2285c5798c5082bb32fc50f415b8cde19320acc78f0f8105560328a79043a03a2003c0072609053e0038530829b001c9c64147800e21da0a2c0071df9050e0038d5a826f001c44d4123800e332a090c0071dd50476003852a822f001c1a04115800e0d0a080c0070fd903ee00389c681e3001c3f940eb800e1fba074c00714f9039e00387f481bf001c29740d9800e28d206bc0070d51032e00386aa816f001c3534099800e2a0a02fc5370a7e04ec8cd4041887e14fa007c0070082003c51140418dae31fc3ed8be3008205143868129071e09846cc40418dae1f6c38687ad212a264423586b4801f003c0248a1900ca01040658a1d144a1a8c04c82c7016e287c305866901b2017c50b8f1f18e22e0c16480d72869017e3868f17087638c41b6805f1c7e2e1206cc0070cd2182c4f4909f056a2a7205bc007013202dc020870d01b216745798f171b4e27a484f839915fe0ad420f40d98092032c3518a25001e28740328a1924721bd44b340c78d02390a04cc04901961a8c05b8a25001e2874020834500ca1c3450c80c7143e036457980991f72285406f86bf0d9603e421c853711fe2404473898111d61e6a06fc3f112e102665868099226d036691c8967169e2b9c2c540c7809228640328345144a1a8c063866913a2036466b830f0532162a06cc049143201941a28a250d46031c35f80b8818f19a45798b8318e2259c5cf92591a82031a06bc6cb1801032e05b8a1a818f1b2c9014041801e019405b80491436287451289ff0d46032c3b580c712ce259450a8b4f0ffa345c15884e3064e39341f583750081032e0078046818f003c05b80c7143e1dac5128049016e286c35180651432259c5bf88fb1b5a1afc07c84390092286426480ca818f012450d86a3144a287403289ff143601240638a151436012450c923912ca2fa4069d04b1d31031e334860b0ed6345c1588f1f12ce0fcc1f5834b069a0d1c4529234816f001c007870d07661f8c28882d700ca031c0fa8b87143e288c4ff8a1d13d2285c15e8669016d031e0fa80c70fc60ecc38682170192287a068c60d0c1e4712064c0491a02055481c8baf052645c47fa83db2825031e386800f07661f8c7f58aff0b1a144405089e913fe19d450b8a1d057a019405bc60b153a104c47e82ee814f001c18d8a22801f003c3f1870d0daa1ad40538049255212f483e80b728ae00e41da946c816f003c3f18b98801f031c0a28065014e1c3436a9137014202dc35a843900922864396800f07620d745448fb91d3e1dbc4b388fb0a6e098c2448e56801f001c06380c9014e1c3436a91370d6a003c05b80d11f6a18ec34e801906ce0d9416d838305c2318c243852a81a31c3436a86b5009241f424f926081972bcc29b40c98e1a1b5406391371f721c3436a86b5018e05140539137001e0914024859301921f5c1da835d007205bc2258445009e04ac17b40c9818e05140248e9f00ca028438686d50d6a10e450c859d093e14dc83e88ff09d23ed2063c70d0daa1ad402480a7018e1a3c33280a1016e28643b5896517d2286c0678a1e818f1b5431b8b311f6902de36a870d016e02e689b9272816f1c3405b87d728ae1b5435a80a720e618ec2649316816f1b54386884f0fb6028435a80a7009228642ce8e31048a0a2421c872d234e1d64332876b12ce25bc5bf88fb123a2894032861701562e0c26c853d1436096c08285ef09660422055c5591435029e36a934c8143001c511409d87b218ea044c213043e4552041c00d076a134c92983d90c7606cc7fc915505b632aa040c6b7001e1ad2039c0070fa20a443eb406d800e32841488da680cb0a840248e031449017e12283ad03b101560038a271d42287c5118a251c0e262c5cf8a8e80972c3c023c681143900464e88c591335001e0448a2100be12e40038a1700da266c03289e90116011c436801115e6274402581f100aa27fc1898a27009228640508073205623c447a88f917d637845d18953113a246433f912d1976533c2a986f70f5e1eac1b686bf18ea1ce433881751aad01b60038a17011228840258081144e01b450a84cb01a2344c50c406d80ca27a402f8007142e01544ff80110102289c607898f123a0224510804713a2262425c8af30bea3eac452898b17d647840578d6300da12dc2d581151cde33ec1b7823306a502060248a190096011c00880730fb21b0c96f947f0192287c50a8071143a1afc498407380be001c0448a2109720044579804713a201544ff8a250d46240a036c055252a27fa025c0c70096001c0328089008e017c0248a19144201b4039869101022fec3ec8ec7144a0fe42ac80a70d7e496448b8ebb142d01ce036805513fe0224023800700ca28844f489d1136e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f320a7c54d1f163e4c3d9807d0756435c0a783ab21ae491c7c987b30dae051435f89d7014206bc8ef877312ce25b44b2892d12762fa47dc8e9908460a940c48187031e032c89183c7078a079c50f43c794b22d6c52d43c5947e412c53243ab9f261ecc36b86bf1f1601f405083ab05d20b940c78329019631ac7cb8e99143e079c5368d1314cd0eae7c987b313ae1b5c07883b707563ee21dbc07b0a4a0edc27d417196ee40bc51e4009a50e05c4004414f829e0ede1ec908087573e2c03e82e905ca069408b439181f21c745a541af861e0e4405081af075508960d28224835f0e44187839b035d0ece7cb8e991e4e0c2418280850732140c59588f714da25bc91c41af872206bc423830f054e009c8869139004a3e5c74c8309060a02141cc8b2b144e46cc55594b4875b0e4418783ab87363e920d7c0a107220c3c4c88b3505ca0b8c03e8029035e3e921cdc4c91f720a94146c1d514fd08960ea9131061208940a8828d07810e5e78984770d750e4605382a5070f4f4c05043738c161bec59d436b83c629fa1b3c78d0b4634c21b2c69d0c790d8610e86ba86b75074375429181da0d4c70b829086a7087c35a434b803646921a3c56b0ace22c2122c46f07f9072e12287250d6d07260e481cb0c221ffa0e5c1c90c9a192c0e58410868707045674341834e0cfe0eb9210867b08a419dd0b502dd00be01785be86731c043a44333838237443de86ff19f50ace38f82b2865b0cb435a43318d6a1acc196c21d00510c6e5a18b971b122a8a18cc6250c56183c12b9394862f03b418ad47302dd067e129881d016a31b41f788830c1e067c315431389720c447ce80f70e0234bc4b3856f0ada2dfc40e82530f310c467ce8b3f11550c2e286816e860730fc0b742b384521ad20edc4b70b523e7434384b91f5620344b6896512a62fa48628503026239bc0ed8cfa81b7158406d82b309c109062a984e283c317a461d830683bf3214939409fa4e609049d181df1f32027c0f04301a4f641448cc8039097a53043ac42f7865634ea0f0c97503c20452178c2e505d206cc08b42ef865630640de42e7a4321eb41368ac885c344b49be809485bb0fe431a42d78d2637ba169c55309c10b267dc921d001a061c0d3811504f90b0e28a80f10d1e31aa160c6f100e90ace16088e2809b0e1485d8b93009a0b941748329227107a6202915082e300cc01b872516a9002626486b11622491c1598723157e1f2481f9253014a0c1c19485db03d20dac006818b0d760a64012817100121052159ce310fae3c5c8d994b524e61ad4839823d088a00a4999941e852f1a1c5d0427d94fe014c18442438d7e274438e86b704fa46641db8f9504860f7213ec6bf0e3a003c13e802319de0ec40408b9301cd008e38e86b701f2003c92385f301ce4a1c1ef802323660e6c14c837326bd008e38e86b701f2127c930844515864774a0f8fb90046253a13ec6bf0e3a1adc07c800f01924a5c81c806d00723c5c24e8ac323ba41cc331826105fe0b8a064c71d0fba4a340648ca084ef49cc22b8aff1b4509ce2af90f683db1dac2af8aa0839b25943088be9163e23120bac1bf02b504fe5d781ec8243078c1f440938d023fc2025d151052e4d0a00ac9d1000e38fc190899b02ea05744e88321133600540038a850242012c50f8e3f012619d439685e70ed625b44b288cf12762d0c5f4800f144e19d46288d071efa04fc0e68761078a1c148098650839b193c14281cd0002356200ac9d10642266c0258a1f1c7e001c00a8093882605d200ac9d10642266c71f800702ea0c3c4e8815d000e2a1471f81210642012c50f801504e62884337876b12ca2fa4a338d070b3a04fc2ea83cd144d0056510866f1336054c50b876b12ce25b44b28953119e24ec5a18be928ce341c13b8039002a16ec5949278802b04fc452899b0126205c00a843504fa2b1432887610c2606fc0e6928f05061efc5134277810a04fc452847d0126205c00a843508660f8413e8ac5178a19443b08613143a06fc0e6830b04ee0a0c39b87bf0d7e289c391915528d509f609f859d0dee1be437e8731144e0eac6ac8f170362010c7544093810a20fc41380930dfa0a1415d80430ca21d840df827d05060c2c1ad87bf13fe0ec451342a9a52a50fa107c59f041d02d605a82a882171a3c08540b18b5202c2158c413063101460328050810344dc04041eb860207aa0f2c72703c9058e1958162855f008c99a42ab8a661652004c53300110a8629984d4801714cc005429d8a66136a14cc53308a10a469f28a18851f150c50c428b8b062862144c549143103b60768a1881e703cc50c427f8a9e286213dc545143109d62bf8a1884db160450c42698b8e2862131c5c3143109262be8a18846715ec50c422f8af22862114c44d143108862218a18843f113c50c421d8892286210dc79300ca375a10cc79300ca1e6a10bc79300ca33a2068c76501a1084e3c68cfc841f1554145401f88c2007a016c55f0059017e3b1805e840f0c54169410b8daa042a0fec7610795000e2af800281b31e3c9ff405195f60362024c04900a1040e346810283eb0c8c61541e78cd250d20f2c03719b5076623182f080571a3401541bd86562b620ddc4c9189d03d637080f483631f7448441a9801e289a074d20501d105ee1ea92c081f738fc07d4165841e) (q (ReplayFast.packedGroup 6 0x3152161caab06590a466e28290855b0bd447e8c070e2207c4065429185220874564831700510a4e6988913091a46e2148cb0d02dd09d636e8241067608745644265840a374c469425d9e3a31547b787651f6e3cda120c2330f6508ee2db8e9d026315843e640d397a22e241c2801124e64a846d490eb035a4c3403b82e31726045c1cc87bf250a1bdc0ef40cd9af209040da918080230044050408f8d2606ea008c01114360334098924702ba1dbc4b28be901a604c404786dd0992089e38e86b701f20e447e1869322e23eec1ab4201893a4a8a0ebd1371f7105b6686914c8263004406689d1144e05b44ff8201252a286c0ae808f0ede25945a18be90262168c70787bd0dee4a74069c0d3143d04c60b689ff0022289c06689d102ba1dbc4b38ba304020adc047827502621b9c34e87b306da075a0b6c011011e1454078816d143e1b9c50d8a27019a057433a8e1912ca2d0c7cb836716ee1bdc1cc8e2b08da2b241fd839c83af234416841a7a20628f20b6c08f0d1e1b9c16e8f8f06e2004406682c315921ecc6bd823b05ae099412f92730456214c6c0807f0cc104c6008808f01e2190a047c0a1143a023c066813113a227fc50f9295056e2f9a047ca1d02da0334008815d011e13243b7896517d2285c50d81a71f71023e26480cd026205b4007801102ba2744923876f12ce25944b788fb17d2247450d89ff142e2bcc510929505521ff481584930c1a023c5ed41a7a48e41248158407010a0ab40f187d4826304c4050415f9f862c32098cfb9048e0044264816d24260514066924702ba3a643b6896712da2594496893b17d2286c824840702620f145ad8a1e826345c438e81d701961962047c131142e0b3c4f480af011e082c0af416d819a00440b68a2701423e5c3c684c91f72057474c876f034e25945a18be90756372437b84070826321450f416d944e02847cb878d00223c9c7dc80cd02ba05b20d3c15d295a1e345b28e0e817b111c35a4079852203cc9054011817a1ac471384c9014202f406683891f2e3ee474c801100f2289c113898b173e0b2419781d5034e0c24182818d013624441498038844f1ed41d085b30dee0d2436e86b51f86321203cc0110a4a3a647dc8389017a161c06680791c7e0a5c1648965168609744f286dd1f2642d42788469159101e67dc832f03aa069c182921d2772407403c862d044d0b2614b92ea84bb3e5c108c5b30f1a0972008cf97071202f400880cd0dba0b22008ca27019a00444b28b430712161c3da83a10dba3e4c37b86b50d6e3f0c1308e8f0cc608441a487bb05f50e260a280bd0ed625945a18be907123e5c7dc8e99144e1ed41d08dc90b661bdc2038c8506910e8683f8a16871305143b58965168625b449d8967125a02f47cb8fb91d32091c1d08389158e1bdc83f8a268743091c6d1892107320f1c8178a6d16b629d217dc3dd06420bea1c5c3af02ad0bee1eb902f0f1a2d1c520421193ca2d8c4ea40bd9c4e02842c380bd20d2033486b9247000e032436e8acb036302646b1876d12ce287c50e860b11fa06be3c889fe82db2d94748414f8dee2d949cf41478f1a3a642d9825c817b389c05084c91f2e161c05e8f93144e0db436e80cd000e1dbc4b28b4312ce22940b68ac9029e0fec14b8d0d028d05b63c68d6323c24e7c81786f71e52280a0a7c0070ede25945f48b4312ce23ec0b640bd819a3e5c0a78a27028a001c3b7896517d22d0c4b388fb017a05b65648acb05f628841ed8a1708a60d143c6907f0b662f3c37b828706723a4446a8213115a1ad20a7c0cd000e1dbc4b28b431f2e289c17d91e105f60e640a4cda31f7103360d780a1029e26441c5838d0b1e211c0a4807b0362491c94c814507421dcc4b28be9076e0a9c19580cd010a3a648158a1a819b0c1c18483b9221a05b410880cc876f02840d7814f1322163c423814903624a640a291df07421dcc4b7891d12ca2fa4556896d12a6259c47d9247015e114c1c289ff142e288450d8af313d2412425c849317b60af406e840f19f639bc6e9825487430edc86141b1829e02840a491df108e0e2c1c281af143a289c4ff9295142e1a043b98965168606c450d8af31776383ca338399054e0cac50f926f221d06c605081af029e26442c7814923be285c4238a1d0d021dcc4b28b43070a27fc94a8a27054a3e5c1db8c69019616cc9d68c6b1c1d0526264814f07aa0e840a4924713220e1405081af1436285c3b7896517d21b8c011904b143d05264c8858f071a1f7486181b108e613240a485fb0c0a173c2e891b322e64d7a1d0c4c907be053c1c280a1035e3ee40b98f970ede25945a18be9144e266c50d89ff252a285c5798171074240ac5cb8ead11990f7e713814f108e0e1405081af028a13243b9896516862fa47cb8a1d144e266c51089ff252a285c8628f79206a37243fe840b11990f764cf902f135d0f6e3b9896517d21fe4524840f0b6214021ebca7b205e290a167c9e914361dbc64f82ce87ab0f6c1eb9299248e211c05081af028a1dcc4b28be9143613241ea43db99660f5e1eb814f070a02847cb8a2723c250244b28b4316ee286a1ebc14f1f2e389c4238385014206bc0a284c923c21dcc4b28b4305f6289a1eac2cf13d10f3e0778abf1b890f2e50e8b410c550f1e5618bee875741fc3de85a31479079e3c681710b66) (ReplayFast.packedGroup 6 0x1e3c6e793e9056e3bfc30a81531cca0674a3c4165830228840008a270dfe04540088a15143a19ec3b589651686259c47d80f1212a059404f81730aa627fc2d18b770a7614dc68b8f410ffa03841e487fa8303288400086f7020e287433d876b12ca2fa45798a170a02101c331865903ba032a083c1150002004450a8a21143a19ec3b58965168603c4513879313d2041c6698d8f02e605744e88e090cf61dac4b689531dde25bc48e89651686259c5d18b4f125a2bcc50b87bd218e165c4768faf16ea067421b410793d204540008a21143a19ec3b5896f123a25945568b4312ce2d3c0788a270dee06040c289d1020e05740c441078022285470689ff036e1e342aa81071d5e0ccc2f841b79b8a0b0c1458c0283130ad438086ff0dee16bc3dc87bb006221ac1564185800203c45138165087a05cc2d18e0e830328840008a27022a004450a8a1d0cf61dac4b7891d12ca2fa45798a171936076a0b9d095051609b48ea41158002286a072d21905ce0a2c5c440018142289c00080e527e2045484d87b5143a287c4ff89d1002a182c91d82b71e9d039636b87e901ca08cc3d541078ac23d0a072d3f10dae1fa484d8b2d0f56041c6b980e51af1045600086d70e161adc083c7e917c6041c7e240e584d652d435d86cf0531036e6b1800712ca2d0c556939f173a285c13289e881b31a5c07e40d3861e001c8f68386819b004450a40bd968a290a05cc46308ca1382000c0010141027e1c28403087a49cc12391f880b724b45a788fd18462c6a000c001144d0136a4592728003004450a8a210d0e3e744b28b43009a016c1cc80010f6a4b8c8f089ff013e1ef405c8e0907da02f406b81531336034c00a89d104760adc1b78184817b28847ce896516863de41d185b7105621a434383ed05da0e644b6880f0c7e2a5c4db819113a24d0c939899b1f4a05cc11d801303a22aca05cc96516861ed404f87bd0b3a27fc1d18a211ef20bb400892e307321b7450b907f0466090405c8a1f01ae07c41e640b993fe1b74349939702de507c1c68d8d043a460c0b5409f8dba004437b8ea10d6a1adc98b8bb120e606240728f948003013402d83990dba28847ce8965168609d405c907f142e027c0268275002228545108f9d12ca2d0c3c680b90f7a16dc02d81410dba25b449d896717461a1c4f483a51056000450f81c9017a0f8468c90630aa601845e889d0817b1b740088a15176218d40c780d7036600543a089d08003013402d8011142a28847ce8965168609d43c680b90f7a05042db89e9074a20844228aa3101241fc50b859d0d0e0fb41cc86dd155a25b44a9896717462d3c31f80cd036e416c00a89d10e3e0ad401c8f1f000234649c9939d0aa62ae44cd82550a3e059ca1340018c2e0f841f18bb11066063c000818105c102e600882750f1a0d1402d839914423e744b28be91686259c47d870103c2285c5e780bc80b71b740088a211f3a25945a1805b0f6a1efc37b86b50d6e4c5c5d8818902de40bc9398a1680b71b745108f9d12ca2d0c13a878d205e1efc50b86f7017101360088a1514423e744b28b4312da254c4b38b4f125a1a1c2f38793143a0fc416e805b009a47844ff8f790746036c3de80d9189a393c2db9393104e094474e40d99f3a25945a18f7907e225b44a98967169e1a1c86284e120fe03649c98827120a15dc80f8f4481b70e8c5108011142a3e744b28b431ef20e643c985e705ba0fc44b38b4f125a1a1c75086ff0f760ce4413803d142e382472780db1d3a1c0c46089d124de26da01ecbe91d5a140c04987fd0079013650e805b07321e4c2f38011142a288416e83f11f3a25945f48b4312da24ec4678687068a084c1768ddf1af2013400a89d105221ef4149859d0282093445b8a1705062f0450f939d022a0972148c2ed068a28840088a150dee3a8437f8701116e0f9c50b939d04bb120c4cd421380b61e4c2f38011142a288416e83f11f3a25945a1896d1276254c4b38b4f125a1a1c4f483a5074e084c3de859d049a097472785b72726209c40d8251a03e1cdc1288f1c84bb16742f3883105220dcc50f424da0fe4aac1488a1e842727a41d386f70f760a6c21e8a1680b71e4c2f38011142a288416e83f11f3a25945a18967114a2d3c496868704261efc5ce87c10e02016c4ff8c4d1c9e16e40639393104e14d440d901f0e06230462a8f1d06321d94126835080b7004450a8a211f3a25945a187930bce0b743e0859d0f7e1c0475086f7173a084c50b83f112ce24b4343825d0522120c2dc899b01264e4c551882700b60b2216ecf9d12ce2d3c49686870f1a0b7212ec213142e1bdc21e4213802228541f88a211f3a25945f48b4312ce22945a7892d0d0e179c3c990c5205e024c9c982dd0f7e1f045e78ea10e020ce42ce882710f20a4480f825d13fd034e19481b308f1027e22b9273013e00e4715841d022a4e0a066c0cd01a5078637b81b79c5649ca05ec2750dba0e6437b86f90dfe0ce471586b50102371446a9317172635e45d886351f2606dc564869308a602f4520803b04250456390871f03c200e45d28115014a3172026c385009a47247c542c9a03e0b2216ec8ef0ec20fc45738c55272615dc362880285af2e7c2ae429184660a44390871f007203cc0b5821d0d5a486a167d26f24d205440a540918b7a024402e42c99e6e))) (q (q (ReplayFast.packedGroup 6 0x25b44b28b4f174623ec4a9893b142a01c450f8a2111763c54270866f07c202544f486dd176218d40c7808905a20db407289ff0c461e44154836f087246c43098ab5180a1fec77185a50b95022602686dd000200244e8924700221d9415b89ff0762072c04480dd053a08aa04ac011001200044e88015019a179c3b78967169e491c50a807109c20f844b7891d144212c478a8eaf0046287c4b28be9155a2e8c0268793056a2ec40c782d1018a03c44ff8791055246c410786130ff60252078c76f12ce491c1a2866f169e3ebc757896f123a25945f48aad041e0254457837f04b6094c61740e5876202248ac40cd8046002400089d1002a01349238011142a286c50f8a210fba2d7c984866f035e27fc1b68771056e259c47e8b4f1746033442540dda4e6115c4c180390dee05d481f40cd831e1b745d8906907c20b4a011c0110002491c004801500461dbc4b38b4f019a01c407240c58b4a03742f8409590822a8c04a80c481cb13841f0804d0012000436e871d02da2ec2026c0a100120134000801101c903be8d8902311f903969238a1502ba1dbc4b38b4f14363a2c50e40c9956a0b5404fc61b08e1013605080010d62008c0048001002a491c00790770361008e06480008013028400092470022027ca5e804d001e1b74004829d0046036c7fc80e501ae08c2072c385009232aa06dd27103660274027402380121c7401180f91e2e0e1424f88130bbd02061949016809b000404f92470022003c36e8041019a020402682310cca036c000809f297a286a040c001248e0334008809f0dba0104a5e800f010208c43328a1b01b7155468b83e11762030e0d980d68103000492380cd0022027c36e8041297a0b1c1a2838517a2072c1e780ef151207bc2a98abf00721dbc0d681b316d61ad4040844b088a259c4b2896f0076015c21c8b93005223ec556891d05e20e6407f80af00d620dc428805f1436030c2f8847b0a71030e2cf875d14822b944dd404d870a09da020c71d01f20a0435b835722e24c5c0268fc2807f2d3c27083eb09c6393c47d88fd057a2ff442a88d7007e010204fca1d019a031c000809f248e0044038409f80021f742e9400181420004513403d8aaa030a000c0110002039401e809f02ba1dbc3968a1b142a01c4061409f8142289c04f803d01ca1b5c39680010022285450d807101861dac3b7866501b62874118863502722f4423a82f681b739448138a1f197e26da061c5a30f1a259c4b2896f01862d3c47d8b43232a247409484e10a6e48ac10183c918e5027e0508a27013e001c01e80e50e5a0004008878d142a286c03889e913a2168c78a876f056a4e3c4b38965018623f407891950c2618444d0409f8142289c04f803d0002004406d8a1b00e227fc083838512ce3f444b240db807a1e3404f8001068a4fbc1188665295a4b5204fc03d01ca000400880db013e02849f78a270f22285450d8a1d13d2168c08a92d50c32256a06dc0a1144e001c39694ad0f1a1dbc4b28a15143a286c72885550186465204fc0a113fe289c07286d717a200f40008011013e0c3c09382ab08d613bc0ab409f81ca1b5c5e88553070a00f4000801101b6027c0abca15143a286c7288a1e81b71dbc5b28967142e23ec0f3403d8022039401e80db02ae00044ff8ecd0d3a4b8a0b2c70b2379055e36b82fd0462357410e9317283e521c0ab403d807a028206dc0e50dae05cc07286d700f2059201ec0db143a03940c089ff144e00040088185143e31c44b28b430c1625b449d86690f1e117450a82ed032a062401e8c4c832b0004072818113fe061450f8669144e1e3c96a81899c122bca0c2c6d70e1632fc35a8ecd043a09eca0f41818dae01e40b28173843a0cea0b2cac90629055e145802881b7289c000815702ba1dbc4b280db02ca28744e889ff143e182c154416581b60044000815702ba1dbc4b38ba3169e24b4072872d0f260d1450a8a1b143a27a44e88a1f0cd20ad48ff8be716ea23bc7d781950da216848fe83470469036e008800102ae05743b7896d119e259c5a7892d01ca1cb43c9863f02ca28548f081731c12036a0b9ca1b0f1e282412c89ce82cb039436b870b226e05ba0abc0e502ae059450e89e913fe287c334860b057a1e3c78f41658dae01e41c28bd106d20a2c136941082af039436b80010e160acc60b83530d6e08744c8941f05160a3c14482c3066208f412f8239077a0ba401c945326de1d4c0ab41298ace116a078cb4f01e104565bb85551961041e07286e700021dbca04830f02ba0e1c9268d3b08ea0d92078c8fb09c600fc29d403d968648ac5f48bcf154600f445b40e5814200040788a270022041c36e82fd165a25343d5815d0252199408a86f714360d9c072838f04d6137a08ac6dd0f562cb409486b70d6a09841df4107820e00040788011142a286c5108a1d143e39440b982d913a1041e00080f1144e004408a810705fa253433286931d9a059437b8cd301ca27fa0b2c6dd0d6e1ad449293171761041e0008a270022045450a8a21143a19ec0838cd30f2603c40b989d11c1219ec3b58965168625b44678967169e24b457982590f79041e08382ed022a00040088a151442287433d876b12ca2d0c0788a270dee1bfc380818102ca05740c289ff036e1e342aa81ab16ed06164e88a150ed625945a189671746) (ReplayFast.packedGroup 6 0x3f635f870b0d6e1ad48d390dd01f90456032876d19ae259c4968b7f0e661e644db8fd914a1041e7cb8010820701945f48b43179e2e5c55d40fb80ca4efc7ec89be81e303c40d48a7a81e31dbc4b28011099203be31f80e9818e285a072c0c7148502e603282170d822a544b38b7f0f32044c33d87f90ac6039403282170ac62a544b28b4321da2ab44b6895312ce23ec360867b04ae094c64387370eca18347ed80b91056235479b8869087e1c4417a82f90f7637b2072c0650eda25945568b4312ce24b455c8f6110ce0af41cf91691d0208dc0e740d180ca085c3608a9512ce2dfc3cc81131f8e158c7b08a9512da203c4a98967125a19ec12b82a30c561cf4217820c8193044c313936104ae15d2063c06517d22d0c817907f179e3df414388d28023004405040b980ca2a8c19c89131d8102461b68090812701940774011942a004450e4061800246a2008c01113a20334030867b1441018600a8060812305bc6d18247078e4a0a043c065052900460508a150022057450e80110122033434080618ede259c5a78ba316fe41540308765010d024600089e313b215a4063406180ca01843b740878c1e183419380c880230044050406980ca0dec2b980691085016e032870523810046008805b145e21c4043800100ca1cb42f389d3146e28c40318a290cd21dac4b3896d127625945a1845d16fe1ccca06809300ca19a43b5896d119e259c78f861505760242049c06518823822048c021103623843fb84bb07ca10342184087801e28e203cc06506f62e14088817c80c70194334876b12da24ec4b28b43224a11744b38b7f0e662fa45d18f1f0c2a2f3c15a82bb15621da428281931ab2066c18f806280b7016c50e407181da378c03c406780ca1dac4b38b4f105a25945f48d07082625b449d8ba316fe2f1c190939d010e0f8c3fb88cd103607f4142405b80222744a51806700ca0fc43b5805b12ce183c3068b4f16fe024c41687331569019e00094a322ca29cc305805b8ed6259c032805a80c3259c30a80650ed6259c5bf8733178e3c7c15d8c092692434a026c0670ed50046050800f142a013400a801101162a9c3b8896700c21cb40388e0880c300040328ba3169e24b453591650c2a0182045c70b0115018600089c926aa10247748b1b15ce40dc425846504b62ad2008c065009a005400880b900c229b451f89f30f3a4e94048876f12ce25945a78b7f17462d0c5568b97267e07f41038aba80c3019405c8011009a00543b7896712ca2d3c5bf8aad17d21ccc87e8061149227f419382b5274a0814068406180ca1dbc4b38b7f21fa1ccc030896481bb01943b7896517d22d0c5e781f28173004402680150e161cb465f8aa70ee2259c00d80b914121acc641833702dd02e60268011002a32fc553877112ce006c0328cbf154e1dc44b3892d0e161cb4641809f0d7e378c4bc836d062e462478e4061942e007e0328be9155a2d0c3ce8b97179e2ae4551820713d100460008065009a005400880af14d602e44fd82b522ca1a04945932b12ce25b44968b4f1746185447e88cf09ca18340348061003e2ad40ce884b04b618aa05cc00114d61cb465f80e913924d543b88967125a2d3c5d1904f16363c74034908d0172096c368404d8002278c4ed80110e5a01344b3896519063824000806517d22ab45a180af13c627945bf8b4f125a275499f8bcf064e03740f88cbf000e273434083f101ca1b3418c8dba81bb26c471f800100ca1a0c4f18b4f064e27945a18be913aa2f3c5bf933f155a1cb40578c83125a03744e683f101ca1b340cc862a81cb01945a7881f01a220ec80a81f681bb00044f1870b013e1afc6f18dbb06da0c5c9b5409f85660d4c2108c8502dd01c63b780679906259a026d23913b5004600780a1142a2874008804d00e2027c4cd8067000e1dbc4b38b4f2006382204fc0010e1627ec4d68b4901162722026c00100e2001c00885e70e5a278c4ed89d30ede259c4b68b4f119e1c2c416804d01171a5c6949272809b0fc434089951362013482b840711be198c0df8b2f03324e4c55c4071800200440458071133a28dc62c8967003603745004071997e01c4553877112ce0374000809f1412006c535409f925a027c00d93b081bb1c2c65f86b3066e49ca04fc001135a0c744e4408b8022276c4e986810ed625b44678cbf0e16013420381de8023028450a800113a20044003809f14d6022c536409f835201944e88011000e03743b7896712ca2dfc5d18aad17d243f439980e500ce27a415a937d013e4802072c065133e265c3ce809101a24e9206ec001135a019c049408b934a28fc4f9808b025d00462f380a1142a27445138cbf002103360008a2480230004032807125ce2a9c3b5896f109a25945f48b4312ce2e8c5a78bc7019a27044d28a3f00ce31845e78f8d07c60042066c00100ca4b9c5538bc700e21dac4b28be9168625b4407896716fe2d3c2158733064e4ed40cd881b179e2e5c13c882680cb000403240c58f1a0eaa05ec04b0bb6454205dcc89116d02565048c55140102265f48b431c1a4c3a038d40701f501761418102809b265482189b08047290c2d980bd22ee152c02e8287091e04f44694011802607d405d8161010e082a004c469053100060508001001e008c004800113a200540269247002203342f3876f12ce)) (q (ReplayFast.packedGroup 6 0x86a0c2c6c90e6e094c09a415b8b6a3daa0a0c27312cd032654c896716fe09e43378139036225945a1896d1276203c4a988fb17461be40c487f9030a050455c881b104622d4551885107262194876826d038e0a0c064815b03421d9430882d105aa10fc3ca81ce83f725945a186f9030a05044b38b7f036225b449d802f03862ae451486c7035609b445b402f8df206140a088b5005e0ea414181fa846722d406441ef9532259c5bf81b112ca2d0c4b6895303dd07160c4866f0df207840a08a9912ce2dfc0d88965168625b449d89530426081414883a5106207bc0e28232852300bc0e1c1b10426081455c402f828222d4486802f0751032633786f9031207842dc83a90192070c738842d0ca10a3e4ac8a99138507be33786f921da07ba0acc5bd07460562145c27b20563a246094289855e00a20ffc55f1e2a024a0f7cab9103a0a2439d400183de000200fc0a1002a007a078c0f106ee15949d941d583aa11fa0ddcb7f1eb2373c043401f801e007a0cbc5591459025e33a81ae803f028404b8197003d02962af8cae812f0a2c05280970516029434781ba81d303a44b241978e5a1dbc4b38037019905fe1d7905e820f2d9c10c40a58142007c0528a270067287c0198a16814b287c00f80cd0cea019e396876d12ce132401bcc83142900d601a85cd014a07fa019c6751022440a00fc28b003e38243478f97006e00cc1858106806f3e5c3478067006e3dfc0b740379c121a3c01b810782de448c0f18cb680cf1a3c185401f803e028201eccf502dd007e51389d1143e00f414581071c123e5c06686d5067a01c450a876f12ce25b44b2893b032e007c4db8677142e266c20990c502fe019a0cbc69d0615007e3b7828f12ce2dfc1028965142e26dc4f4801f0cee065a147cfe7007209a40b3809b0715041e050876f13a2041c066420b8162285a04bc24f124a3bc201ec0a1144e286c04b8a15019a1dbc0588a170e5a00f470440978142289c04b8ecd13fe1dbc4b28b431f723c9c105409785161a7436a8096851700ec05041278b72056206cd179053e2bfc071813680cb1afc385905b0d6a049c8d380d8807f019401f428980ca0d0a0cfc065033d0a1e032831a838301940e0428580ca0a6a13dc06517b109e60328c4084e7019413941ed80ca07b20aac0651e3d0006000815484ef019496a4073800201ca036c00100d90156000805484eb0194546426d80ca2982132c00127ed09860328bca84bf01944c9425d8002291a12cc06519ad09560328f2084a3019499f424d80ca3a02120c065177108f60328fe8847701945e742398002379a11bc065170508d6000937a82ff01940bf423380ca4322118c065170908ae032922a843f00047de421b80ca335210bc001150d084e0328d6880a300040284137800204da107c0010ddd08360008f0c84170194748420780ca4f82102c06521f907f60008ee083ef000497a41ef80024b920f3c001259507860328d3083bf000463d41db80024c020e8c065241d073e0328fd68393019469741bf80ca42920dbc0651fb506c60328f38835f019454e41ab80ca40ea0d1c06512f106760328f10833701945ce419980ca22fa0cac0651b11064e0328bba831301945a3418580ca1ef20c0c0650f7d0406000810082fb019429b417580ca14fa0b6c0650f8103ae00080ea81cf0004073415780ca0d620a1c001072904f60328796826b01943cc406380ca1e7a01dca1d0076274450f866900c6033409a8a2080c7003c031413580ca1db44b386c11729045603286cd0f32095c313410380ca19a43b68965168625b449d896701e20ddc61a40f180ca2dfc57686690c161174a0687691d3a4102031ca27019a274401d8011143e132450b860b00c502ee05d902e80772874032803b13a2491c00881030cf62a544b38b7f019a1b0410b813900363ce488c8c410f32154c1b68a1b10362a544b28aad12da254c4b38ba3125a19ec3db863f13fe132408a89b7026a03c44f4413583ba45541978caa822b066c7258ee90eca37ec1f0887b128a015c5cd899a820700ec07dc00f144100ee01d8a2681e30ad405ac0b503461cda05ac8231292374c40e8db30e1100ee07889d10206033407d81f1007602d40a1806514b21db44b3896d12ca2dfc00d895316863ce410d8a091da212e406481350b5a335a064c065220902d603280f1019a03ec01d81f10cf61b041898a1a8077287400080650206179c07d81f1019a03c439689d10022137433d86c1042e2a544b3896d12ca24b45bf895316863ce43cc80c906f6294495f845308c23b0439e862b0dee1c0437f80b5031e2574440821f0452209c6fd812d00764f0c9b540fb80ca033408180f10e5a274461981910eda259c4b6896512de2dfc4a98b43123a3ce408a80fb13822964504821b1da212e46b581351a9615b409e8aba826b1afc3638abb025a04a207dc065022a274407880cd18661db44b38b7f1e7224b4081801109ba1b0410b80fb0f3229441bd8ab906260c4420b83390b5e04d209ec4b90b5e4f9a08ac0cd0022040c07889d109ba28742f38c330d820452081c06501e21cb40a280cd027227443b6896716fe3ce4620896500223a640328b430b6648ac081413980ca1b1c2b18cd6825f16cc64d412985664182093c755234e1ad2083c967003627fa078c0f1020d) (ReplayFast.packedGroup 6 0x39c99e89b7144205cc588884f13d21bdc0718a77073204da0b9c5590ede266c4b7891d12ca2fa450b8a150ca6302a0adc093003e491c2ac90ab0eda25bc48e8a2119761324579414f800231247dc80d71acd033e049801f248e02646938132814b03340008093003e053c0ad90ab01ae1db44b3896516fe2fa450f80cf1b5233fc35f80f523c618d423480a4819f491c26480cf143505760268a3282b7007c049814f2926259c5bf8133248d053e0008093003e491c855876d12ce2d3c5bf81330366319467f86bf0c760f848718a14826702ac103412786aa2972084c76d12ce2dfc070cc37040d024e007801e80bb325c0004045a54e0002021c21f04b1007e0668a27003e010c0228a0b14de3f1c3b74045803e010c4ff8a211f8e2a6200fca27143e00043968043003e185c5f0804513fe26dc10f8677046209643b6837506ee259c4b28b9f02122d0c099820300ba142c070834d012620aa022c043099200ca021ca27008601148f08054808b287c021801f1c123e5c088876d12ce25945bf8b43142a01144ff41118002199433b866f17e62712022c0791442285c0c482131eae09d474e4043944e010c7cb801f029e000436a86b502de4c5ca454043943e19d40008e0905da049c7cb872d003e1db44b3896d12ca2d3c5bf88a5119e2d0c5f48be1022202bc4ff850b142e28540d581590826341c71d82511ab200c4413881b008a010c43f837502aa055c6e681a2824f289c00f8f9701d63824093414797c20002093c76f12ce25945bf8b4319fe077c35f86f7090904463b78965168625b446785e713fe142c50b89b7133606ac0ac84132215040e33a8a1e81930fec36f8001171a030c31d40b394762712052d317120e0ff2047c6f90309007e0668a27143a287c00f860b0cd21db44b3896d12ca24b45bf893b1686045404789ff142e056404380791429023e4ff81031f2d00b601689ec80f315cc1bb821880bf28f41418a2c805b0e7c15e8b43155a3834126819b005900ee00390091e06400a016c1b71061007e0668a1d144e287c4ff81031c11006e36689ff0376286a00ac001017a0a9a008ca1f143a27fc5138a1b0cd231c44b3896d12ca2dfc49d8b4315da06ea003c2c7000302844e880cd003e2884343801f1442000400a803b0eda259c5bf801b13fe001c00889e900be087c120813d144e1afc07c81cb0e3a01b489b820115fd00460088015003e01e4510876d12ce2dfc0d88007142a084c40388570042236c00d89ff11f62d3c02f821f201204f41b686bf011e285c2718c15005a073a047c001250e01a69a8849480bf005400f876d12ce006c4ff8b7f1442001c50a81c3036225945f48b4312da254c00880790002491c5138e09142e08ec06e8339037e381c39b83990d7e04a4079803c800f005400f876d12ce28845bf81b112ca2fa40088079007600047cb81390042206c4a5800713d2090451384c9142e056c04789b7007600043b6896517d22ab44b689530c7e089c35f80b30412374c3844007802a1db44b3801b000e27fa008c01f14421a1c15a89e9056e27fc15d82b9003e288400a876d12ce2d3c5bf88fb0362001c50a8213040a207c40387ff10ae004410f900900be0b2c1e484e68023007c00a876d12ce2dfc3b282b713fe0ad44f48007142a081451081b10426008446d82bb0572207c3ff89651686491c5138e09142e09d41f1840b08820f4a003c76d12ca2d0c01d80111f2e051c5134001814201a4003800113a2491c00f80cd143e28844f4866f15320ad409c896700f22dfc0d8881f014a07fc50a40a5899200044e8801f144201a40038a1f13d20ad49238097142d01a6050800113a2005401d9247003e033450f8a210cde2a6409c896716fe006c0d8827913fe207c0088a15043e402460582cb03fd00461d89247099a3ee44c18da319ea1c8c107811b05320a22000c0a1144e004400380010bce007c4e880cd014a044450f89e91d4228540648a99056a0bcc3ce806903dd0326003801f143e27a47508a150cde0d2c13681c4814b004400380cd13a2007c50f8a2113d219bc1208f968023289c0668015024e0bb44e880a50ede274408880010bce287c0c4866f12ce006c5bf8b4f0022185c50a80c904a207ea052c127022202941478a1f003e259c5bf8965168625b449d880f12a6064417689b7142a070c1198e08814b04440528a99143d029608881270002287c17685e702a60624337896716fe25945a1896d1276006c50a899b038602940174127899200540198f9680030284093815d003e0004513415d944e285c0ae876f12ca2d0c50d801f1d423532093ca2702ba286c00f90ab024e0d9c7044127803e3a82088c01f1441043620d8ebc817f1b7c0b9405d8746049a015c76f12de21344b6880f12ce2dfc3448273002600ac05f8219021a04440fa402b92ca2d0c13a80130056094c55c8965168625b440783391546381c0df805c84a71dbc4b7884d0b7a094a016c255087e16c40164291948626a409789f68507094406e4241856a1db403c896712ca2dfc5a18aad03620902139c6c9054604d412b8b6880571b1c25a825908c200aa120c1c10482071a136c76d0ff2259c4b28b7f16862ab40e181c104822a8a129cf5d04ed07366d6813d0abe28b20e3c7f902722aea04bc66f012e07343b841a18b66)))) (q (q (ReplayFast.packedGroup 6 0x54008933d00361cb43b5896712ca2dfc5a18cff03be1afc37b8095013f013450a40958d6a1adc10e822909824aa200dca17240e1dac50d80b1142900460098fa500ba004200ac00100263e941878015017a38240b6801b05de0b8c332836d046d006e903801a81130224066401b8ed6259c4b6896516fe24ec5a18a1f0312289c00d8a1c8113051c008403f8ed625945f4804d1462440c514402d93820c8c4d2402b80020ca40ee926902a64a0400b82250145004e0668007007e004c0159247005a1dbc4b38b7f01ca0622016cb670059010e0b28000805b000401680430056004c01f810901122ea403e80ee805b010c09a836d005600b401f80130992000464b871d252e3ee40d681e321d602a490f84f328f60c32021c0070002004c015803f0d7e090c1408088805b00ac9238b67015900ae51380430ede00ac07c8a208057004c01f802b00861dbc4b28b4312ce2dfc080802d02e604f409a8a270aa60db40008e09012a4e7c8fd86f70b3a027c35a816b17520464875816e813f000410e8d33262e18142ff9487268a037a04ac0011c12027c0b78ba9001a078c87591c912ea047c06f86af0c12180c24c9228805b004c01f802b00861afc3b78965155a2d0c4b38b7f169e04040c885e7013e289c04a8e09273e1b2438089ff005a0a0c50a409f8002382404f816f1f4e2fc4006948b04d2224c122419180261afc3b789651686289c0c891e11436064c62641919c12027c37b81de8313087c09e417396ce33fa09bc0eb188e314a015c001008600fc009813702120a5c3b6896716fe04d41b6802b02cb01ec1dd402b826e010c009803f02120a5c3b68a211f2e1324015410980021a4c0d9945100fa042209bc001008600fc00986bf05020a5c7cb8a21144e1db407ccfc713fd00ae0158fc7144d03be000813506da0eea072c6bf048601060208000816b0a4453d402b942628344da89990056280a044c0f90e3a1adc26483571f8645c2021c03f0086004a033c68d1371010e34780c3049e3a3c0b2403f811200fc0a2876d12ce2dfc103821f0086019c009871d007e02d4065865b1696491205ac03f028a004c3b6896716fe019c51087b70112081c2b1856512ca2ab44b689530c7e07c404989ff143a4f747ab89e9057a02d2049c00106520e6a021c03f028a022450e93dd0992010a033ca27007e022400981450eda259c5bf82070abe04dc26489650c7e03947e38067032e26d2033c013007e05143b6896716fe18fc0448965040e157c09b84c901ca07c407f8190807f003c5138089007e019c553876d12ca1cb4077801280cf003c3968013197e06a48f08b73002618fc5a18aad205e05cc501403f811200fc5538066807f1324009800f0e5a022465f8697035242448f08c1b007204b43b7896712ca2dfc5a18aad0312066c2af91bb012628744f4861d007d065e00380d1141106460a2876d1f8e001c009863f141202e44f34095802618fc53d80951419031e51c80c7145105ce0b989ec8313004c31f8a39140205cc4f5416d8abe065a044c089248e38247cb89ff144e05143b6896716fe081c4b28b43263e288409a8f571ef2044c50a80dd142d03f68c280fc81ff0b3c00040fd800e04f409a8113028a28345008a0904260fc418c409582e627da044c001248e004c3968189154e1db44b3896d125a2d3c5bf88cf1f2e03f42f38e0902da1afc6f1813504920db404a80ff144e045c06f8089283a16748e140ff800209240b4807702560ba413f913916110256000836d01fe2a9c0c88a01141202544da91c9105a3c3c78e860d19b226620c8c00106da2a9c1ba8a1d142a26dc1f8882d1e1e3c740108057031e238417590570656266a0b6ce090026062438586b50d6e3f0c0b680130e16382404f40fda48e03ac07e8cfe8313004c34b8e090605060e34b830282db0d5c33140898ee225945f4930f168625b446780130c7e02240b681e1045626cc4cb83a3033a234a0b9c2bd073e09340db81d082c31b040f3415b81ca29ea09bca39026e28020a7cc2904b1008e0118a7a826f3f1c5194109964e068a061cecf0001024e3b78967169e1c5a037c76f003f2e040e64013819a000404990ab0eda259c5bf8b4f00de007c92380130abe138409e83e10d7e18ec0618634819f00040a980a581ae0bba009c0131429025e6418a3280df004c049801f248e026408440138126007c92380131442132450f89ff13d2285c15e80968027000404990ab0eda25bc426896517d225b4467896716fe056c05285e7003e491c64b8137027213240b980cf0026024c855815b04b208c435f836d029d004e7ab84dd248e159455c881f10ba20ec003899b136e285c0098c8902c201ba067c001036649c406781fd058105ce00089991416280c2098fb9035a033c06b89b5030618e20adc0930132056c50e89e913fe0af450f860b035d056e00f9247012602643b6896716fe081c2b285630aa60294071813713fe3d5c40d8a1f1336491c2648a1d12ca2fa44b6893b12a61b042c49371196a285a09bc0931441038e000852500f62cd427d81db07b20ffa067c00106520a32052c0cd0002024c00f9247019e286c2ac815b0ede259c5bf8cff0d7e02940d9863b07c2288468c8a14814b024c00f9247143602940ad876f12ce2dfc67f86bf12ca2ab44b6893b143e) (q (ReplayFast.packedGroup 6 0x62ca5a404580020cd4022406580021b5473e80f5297d007650a876d000e259c5bf91bb2012096c2af8b4f12ca2d0c47d8b9f000a0d144f48a1f00fe098422f8203003a16e455188af06f9012e066806500962a9c04dc72d013e00ea032c00100ca001403d8525013600042c2838123e208fc24a409b89f63ee478983d9210242d2043c001000a01ec29282a7166a44e413590b10b0a0e5c27d407f800e096c0028345142a287c4f48f6108be080c130810f020a16e4273817503b22a8a032c04b0e5a2a9c01d809f0076012c55380eb000a1dac4b38b7f00fe02ac032813c80ff012c0388aa70ed601fc4e58a7513fa0ac42648a4880ff000402580b7007601c49e98aa70ed625945f480eb000a021c083836d226a44e41b183c323f201fc66e40878ab2477c0d38a5a80e3000403d832b054e24a40c383b280c70ebc929404d8416286a025c0cd0076011c396804d00020a9450a403b800a00560b7800100e2005200fc001034a2eb200ac24728e642c436c836080272d3c5bf803a800b0004009830f003e3e940538005036649c462481fd024a050c13381d501b500160668a1d002a012c510867b0d820012025c0010026007c1d64005800a0154923401f80c6005414b80010026026c18780050096491c0668a150abe08dc043836d036a06b400f8a2a8137004c03193d300ba012a031c0cd0002018c0258c65036628545108687010f000400292470abe004c18782370ed60db44b382eb169e10a2031c001009631940d98005248e1a745f280cd162a2a2c35f8e9707c20db450a855f1a8e018a025c005248e033400a804b142a157c103808585ae25f2025c00100960054614801327a603341538b350472038c00292471a5604ca025c0cd002a006c02540559a560622025c55d12ce2dfc00280e1248d00ae088808714dd007e4598a0e802f007c3b54015801e0012008c36d006100160098005002e3e9451393d3019a00445108a15002a27fc14b80350056285a01ac1e9000100ae3b5896712ca2dfc5a18be9218a08ec16640158026005c9e9802b002228540028a21019a289c50f8087002a285c3b5821b12ce25942de85bb16fe2d0c16689fe802b004c00b80cd27a63e9401a801480570004009801727a6289c7d28005046a07a40098005002e289c11a8c29002203349e9830f142e1dac4b3896516fe2fa4103821f02de078c1828309122209bc0428c67190900460008013002e3e94187807b191e000400980171f4a4f4c1538b35047201ec0668005061e24a406580e30242004200bc00100260c3c02580a7002e00ac9388c4903b6049485b83fd1069005e00080130096029c187802b036649c462481fd0de201f400b807517ba050a015c0010026012c053800500c207749379269122209bc0a8802b238e10847d4404b8002004c1878055202e006c04d80cd144e478400280af03e20274052827715e6179c02540a59442028e33d8a1c813b00145108a1d1a5a03340028a21143a1b0400d896716fe062470440558136478400280548137026c0a980fe8137000400d809b036631240fe81db0c7602741fe409b800a0182046c66f24c9022e4dc8323133902261178263044205aa043c11124c901e605280008097001c0028013028a15744b3892d169e2dfc07e807914da28e40468a7b04a21b04416804a80f3001c2ae8967169e25945a1896d119e22945bf892d028a021c7ab8f791f8e0224109807910462ae44508325073e3834143823d147e04ec1f886c106323642044c0070aba3f1c4b28b431ef2259c5bf8f57125a05140288a2f0d8200c41bb819f257e03da043c14514ce28cc1f8882d15da01e415f404b863200c63b58b81026900160008013061e001402593d3202e004c0258005010e4f4c05380cd0036011c0188182810f004c04593d2809700040028013061e02247d280a300961a3c0618c190032021c5b0813f03d6059c0b194650dd600a4a2983f71a05021e000868f18321c544888aaf021a0c1a025c00100260c3c00280870112028c7d2804b019a006455380310e1602a45b0814b02ce026c0b1830928ca378c0f1835328a502a64888229248a0c12051c001000a004c187808701123e94051868f0186006409b86eb06b601dc06a8c970239028e000808700260c3c0028089019a285c5138fa5012a01ec49481e3076502564db8a1b143a285405890268113000434b81dd126649ba043c001000a004c04381e91f49021e000926f24d200ac488826e8063001431f872d0ed6259c4b28c83018d00160008013000a4f4c5f089ff143e28744f486690c160af40aa401b854a0002002c013003600147d28a27006a285c02580cd143e4c940098a1f0ed625945a181ab17d225b449d88cf12ce22945bf8b4f1f4a02bc2f382ed0e5a27fc50a89b70a160564026825100622084551887f10ae104c683882d13c235647c08ab903f20b141ba864f1b7637340ab404b80022cd41538c970472038a01ac00100964d0c28f8035078100160668013061e011450f9491144e022450f81f1000e1dac4b28b4312da24ec4b388a516fe2d3c49689ff143a28543058b1b105a2bb403c8bb5010e2ce474e800502ee09dc09d9234811300046108a1f292200045138a1f18423e5c3b5896712da25945bf893b168627fc0788a1c803703340448a2701d6) (ReplayFast.packedGroup 6 0x7c0088665004303e414b4011804200d40084021803a42ac00e801f019e004601084c900224f4c12c8c371c110046010801f00220552010c01f09921afc01080350082008400f86bf000a132400e810d006a4f4c14b8e09043e08c41b68068804300740268021011a02ca010c01d003e033c70484c902ba1b1c02693d30eda259c47d821f0462096c010404d800a007c35f84c9006e00ae031813b02ee03c200fc02b003a051400f402b9c12132400e81450031007e70484c900a9006600e931d02b9005e026802b00d6007c00c8017039a19944be80d31be1006600e8019009a1afc0868297003e006402686bf021a4f4c3b6896711f62dfc035802b02da08c412d8a15013e084c001404d803a029400e806b005605b40ae81c9143900ae00f8019009a0144015813d12fa2e7c4938037029900ae00c804d1c12491c513806b003e1afc086802a80bf00745104051809a007403581e700a2199434480f9136d0146028806b009a007c9238a2700620db4544807880a301ac0028019009a38249cc801f25de00740f39247144e1afc23286c9021a4f4c493812912ce25940968b4f16fe2d0c8768275104e017c2b7881a809b00740268051010a04f204ac01d27a6053a028c01d248e289c035801f259e079c9778e09273234b44b28af316860654142404d803a491c513806b012a3824035801d00a201342ae409582c24b3a035c01d003601ac14b807b22c204dc11b406b9f2e007c00d93d3003a30a43b6896716fe02b4002801d0032007c00d8c291f2e1afc093905b0ab208dc1b68157227245bc1e1401f803a007c4db8f7700d602540b6800500320074073803501fe289c01f876b046e259c4b2896f06da2d3c5a1891d017a05c406280570f76400c6564095803200fc002809502de02740f180c3031a0d741824095800a0064037801f00d600d400e80e701fe289c614876b12ce2dfc0388d4b012a4e6203cca1b22962852038c6bf025101be1d780fc803f006401f801d000a053407080e322fa07742ae839907620ebc4b28a2700722d0c0c086f70cc6106c00f8ebc80d70174002801b003a039c26480ff00e1006600e80b7003203440b6807927a6249c037896716fe23ec04b82190d8e1b24010ca15000702bc5b5810f0042207c46d883b000601aa03cc079016e060a03cc0b701a201e400e80990ed6005c4b3896512de049c5bf88fb17d2247408240d1803202dc03c9247144e0094015c927009a2852012d24702ea0074002803700c6055409d836d215600c40b786bf259218ea00cc0b700f20074073800501fe289c0ba80d100561dac4b2896f1686247450d802500320574062873122bd0066002801d01ce01e407f817501a200ac51380b7003200963b5896716fe048a00cc01d00f202dc01f800501ce03fc0ba816301a2041c01283f70032047406b8c6302220482091d11d1429041e03c801d000a039c07f81750d7e05ac0b740ff87623ffc67780fd094d034600e800502ce03fc0b1806306da42ac01886bf0c760fdc00f8120816f01e400e8005016e006c9e9810702460a5c0be89bf13e2034452d417d8ede259c5bf807b0ab2086409bc36d02a1048e002801d00f202dc00d93d30ede2594083896f123a2fa44b388fb16fe286c082c01d000a0d142ac825d1b5a09ec14582190b3e041442b825b02fa11644034107a48e289c03f8a21143e083454f8216816f001401f8123026e0db405b801b1f2e06248869155020d0626002813701620db400e829701ae04640c3c6bf0061041e00e8099041a156411b4079830e01e49e984c91c1205b400283450ede01bc50a810712ce096c5a784e309c20366087846301e901e60c380d9003a01e20c3c4c901b2060e00e8005006e0554031813b06da03c485580310d7e05de31d931707ee42d40904175803a08b206dc01d248e08b206cc01d01ce001406c822c803b003c00e40d194d228f2003c00701a102e600380b88003036c0004081810200020b9c007063105aea45800082cf3124000416585e200020b1c2f70001056600382428107020c0004157a26a00020aad3db00010126024800082a70f440004151877600020a6d0170001052e632800082870534000413f800e23aa09dcd3b000104de59a800082670b7c0004125a8a2000203ac0750001048e15380008243514c000411fa10a000208ccb8d000104466d48000821b0a040004109842a0002080c007272903fe938800081fb494c00040f9a882000207bcee7000103d60038f6081e3450400040efa6420002075c1230001039692a800081c749a400040e1a4de000206fd167000103568588000819742cc00040c796a6000203ec07d000101ee03d800080ef01dc00040c385c6000205ec2e5000101ae003806a816f0e0400040b187060002055c2db000102a60da8000813b06b4000406383660002025c1a5000101161948000807f0cac0004037866a000200ec0cd144e001402580450e5a007499e809d007e018c9e9876f12ce00dc00a409d8096011400e866501861b5409b401d800a012c396803b003a027c031c00100f60dc485883ba807f0004347832b05ee42bc37480630601007601d80050096011401f801d00ff000402c8ee71f7100769e9801c807f000401d800500960114396832b05ee325c374803f037a02f48a8817f2782))) (q (q (ReplayFast.packedGroup 6 0x37a005ca270026002c3b689651686001c002801b002e18a40fb401782de03dc123805903a6005c06a83c28037004c0058e09099228843b68965168607dc2dc896d12a6259c5bf8003142a3a844f4899b030a070409881c6802f1b7c1b04013944e004c00b876d12ce2d3c176800b16fe00141a28a1f0036157c80491bb2006138412d80d880371db44b38b4f12ca2d0c4b6893b12a62dfc00283451d42285c5108e071be609443ce808f157200ba00bca27142a004c005876d12ca2d0c50f8a1714421e9c7cb4013800e002600180050992002436f927301aa037c07b82ff1b45002e0058007000a1b540044011804e02a4065400d80fa03ba005c005144e00cc00a40099c1249cc22b800d02d6002485a4007819a002c003801b248d002e00280070022005c923802b0e3a3ee41328e2b13de0ed41504007803e005c00180070042004c0458a39145e002c5194021803e000c00380050042045c016803106da05bc1a780bc805b0044002807101e61afc19d816f043a0354a394021800a0044010809100610086002801100e203cc1d7803c803f00443b5801f004225945f4801d000a00440b7804b067d00860ee80050006011407180e1075e471c13e401f803e000c05381f1002e0044003863f1c12004c51c8a2f146602e44f5401f8022001402281dd22fa05fc7008038800f005c008863f000600141a284c91f2e007c01080191c4a001c3b68259139626bc5248a7b12ce25b44b285650ac62dfc4a9880f17d200c41048c8901ea095c24581848033001426480031f72091c0f1836b078e48440558920800f005c008863f000638943b6896517d202d400380191349001e0018e25000e02e44d94021802e004431f8003000a0d149fd876b12ca2d0c5f4815b0d8200b44d28a3f0ff204bc83f87010175007e7cb84c90006024ca04896517d200760018a27133627a40978a16802f026c00280110e161acc0018017003e045c00e8003022e001435a9137028606e403a84470195007e2648fb902be321200bcf9700221324396863f000632fc0d480e925e100460089247002e000c3b58967125a2dfc7d2801f04be04d42b18565143a00141a28020806b03ac012c3b1029100864db8a1f1d4a03d200fca1d27ba003c008c0610022007c01d8003000a0d143b5801312da25944ce8a39145e21c45188a2912762d0c5f4942900b604bc05d401f8022006c704401d8db2042200bc01d248e004c00b8a14803b018400b809a80372854009c76b12ce2dfc2af813d0abe00141a2876b046e345c4b3825b08c6004a00bc011002e07c40498a1d000650244b3892d014e25945bf9447248e09642b285630c4e045408081790331006651f812f13e5005e98e80fb00233e5c264876b12da259449d8b4317d2000c513899b142e04bc0018005068a289c4cd8a1d142e287c101805b0175000e06680030cca007401080350007009400180550022000c00b807b003614949e9876d04b2259c2a98b7f09f604d41f0836d02ae010c03c4011804a007c00180548017001c4dc40038016001435f805f007e004400c810d27a61db44b38b7f11f600dc02093d3004a1b243638a39043e000c804403780f6054c0a84019804a001400e800b00221afc9fd802b0031004601b803f004a0044002801b27a61db44b28b430422285a01fc6bf00160074002815900de00fc02493fa807f0014005806f0d7e00fc024c16320b63e9c6ee8038807f0014005806f003e017c36080250022007461e8a3f1f4e1dac2d98140806f017c3638025002200141a2821f142e285411b85b30e5e04fa015c71d03ad007e00d805d003d009600e802b052e001400b802b007e4f4c01282590aa63e5c493896716fe04d41b6804900be28541098113006e0d1407a824b017e00a2024c0ed00ee05a40954025a48e289c7cb803f00564f4c493805f142a1b244b38b4f12ca2d0c5bf802504a201ac06e403780be4c7401b403f800a002c00b803f00de01240b1816f013a03940f193c1018603041af808880930014005806f00e200de54d805f00561dac4b38b7f042600c45a78ef7125a00141a28a1d136e230407a402b801600dc0a6802b006b028c02f402b801600dc0a681f10056017c54d876b12ce2dfc1098031169e3bdc4968a1d07e205ca012c011142d002e03f8a150016013401a81ec8017491c513801d00fe002c012892700be26dc9e9896d12a601340348ea11799002e002805100fe00940268035003a001406d81750016087c04a400b807e0ec418380fd157e260c0398ebd1fce012408d800a80ff00940268035002e001403d852500fe01749e982590aa6010c27d83fb01a901fe00b852500f600940268035003e02549e98553292613ec4b383e116fe04d41b6815700f3063c1e54025809a00d400d80550049013600e90aa806b00ac026803527a6249c4b388fb00f2027c10f86c70d9208c4001804d142901e6026802b006a249c9e9924700be1b244db8a2700d300444b38b4f12ca2d0c5bf801d03ee01a450b82510b7a07cc035c1c113d101a64f58a2914623e141794035809a00ac35f8011000a00fc01a806922aa0a747fc4069944e027c0088a170342287a01ac005006a014605f8162809b00ac01a800500ba01fa015c0350d7e001401b814b005500d600e931e803f021c00b4011803a) (ReplayFast.packedGroup 4 0x45c00c800a801f002c00780c707b20014031800b021a031c23b80ef029a000433283410265003e00781450001003e0a3800d808e0002005c1030001002603e86eb0231001e3b78967000a320c00a40018012002c00380050002491c0018013053a00341d88aff0082079436f804f01aa0592006c71d001e0de403640098016001c00280011f72027401586df001a2ea2000c0cd0022002c9238007000600049788967169e00240b2805720062852004c00b00060004978896716fe0044923836d20122852000c0110016491c0038003000a002414e80010dbe03540b38cab111e2122000c3b1001e072c0008ff900e60c3455f808300a500460058007000600140078017004a059403e80c9024a2ea401480a9047e004413882230069005e06a80b10191002e06680170016001c0018fa5061e018c08f401780160c3c0038003000a3e94053806302ce032c1b683fb030e18ea005ca27000e002c009863f000a005c00d801f0046093c34781470e1600741ab8fb500ca05ec32e401f8eda259c5bf8b4f000a0d1409c8a15201204fc8dd401d81021a3c385810b1f6a05ec32c401b800e1db40058017002625945f480190039005e00180051f2e005c00d811701be05ba00dc34102dd005e0b781e301ed004e002800324e613240048341022e)) (q (ReplayFast.packedGroup 1 0x40078297001e000c0048e25000a1cb40034005800a003c033800080130034005801d000b0034007800b000219940018005052e0dc400480d5017a) (ReplayFast.packedGroup 0 0xa1019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h96 h100 h105 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z968,Z4079,Z968,Z968⟩,(R (R Z1743 u66 66) u100 100),Z2483⟩,⟨⟨(R Z471 u66 66),Z3545,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1965 7),(R u36 Z2661 36)⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2815⟩,⟨⟨(R u1 Z808 1),Z3878,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2363,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3376,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z993,(R (R Z4098 u32 32) u96 96),Z993,Z993⟩,(R (R Z1794 u67 67) u100 100),Z2551⟩,⟨⟨Z512,Z3586,Z512,Z512⟩,Z1170,(R u71 Z2000 71),Z2691⟩,⟨⟨(R u70 Z673 70),Z3765,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2259,(R u117 Z2845 117)⟩,⟨⟨(R Z868 u2 2),Z4023,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2384,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,(R (R Z1876 u5 5) u53 53),Z2595⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,(R u57 Z1232 57),(R (R Z2059 u72 72) u100 100),Z2764⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u96 96),(R Z2302 u41 41),Z2887⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,(R Z1584 u96 96),Z2406,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4145,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,Z1312,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u117 Z2786 117)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3841,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1468,Z2336,(R u57 Z2923 57)⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1693,Z2431,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4083,Z975,Z975⟩,(R u36 Z1747 36),Z2487⟩,⟨⟨Z481,Z3564,Z481,Z481⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2665⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),(R u105 Z2197 105),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z824 65),Z3882,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2368,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3384,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z4113,Z1000,Z1000⟩,(R u36 Z1802 36),(R Z2565 u58 58)⟩,⟨⟨(R Z522 u67 67),Z3595,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1189 u8 8) u32 32),Z2005,(R Z2698 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3774,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,Z2268,Z2850⟩,⟨⟨Z876,Z4028,Z876,Z876⟩,(R Z1555 u32 32),Z2388,Z3204⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3433,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u117 Z1886 117),Z2610⟩,⟨⟨Z565,Z3652,Z565,Z565⟩,Z1274,(R u121 (R u105 Z2093 105) 121),Z2768⟩,⟨⟨(R u71 Z721 71),Z3824,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2311,Z2894⟩,⟨⟨Z913,Z4046,Z913,Z913⟩,(R u1 Z1647 1),Z2413,Z3246⟩⟩,⟨⟨⟨Z440,Z3501,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1938 70),Z2649⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),Z2791⟩,⟨⟨Z778,Z3860,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),Z2341,Z3052⟩,⟨⟨(R Z947 u67 67),(R (R Z4064 u32 32) u96 96),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1699,Z2437,Z3304⟩⟩⟩,⟨⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨Z980,Z4088,Z980,Z980⟩,(R u36 Z1752 36),(R u57 Z2502 57)⟩,⟨⟨Z493,Z3570,Z493,Z493⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2675⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u105 Z2207 105),(R u117 Z2836 117)⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,(R Z1529 u96 96),Z2374,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3390,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,(R (R u36 Z1820 36) u44 44),Z2583⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,(R (R Z1210 u72 72) u96 96),Z2019,(R u117 Z2736 117)⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R Z2274 u100 100),Z2862⟩,⟨⟨Z884,Z4032,Z884,Z884⟩,Z1573,Z2393,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z577,Z3658,Z577,Z577⟩,(R Z1291 u58 58),(R u121 (R u105 Z2102 105) 121),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3828,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1449,(R Z2326 u125 125),Z2900⟩,⟨⟨(R Z924 u3 3),(R (R Z4050 u32 32) u96 96),(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1659 1),Z2418,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z450,Z3510,Z450,Z450⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,(R u70 Z1946 70),(R u36 Z2653 36)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,Z1334,(R u105 Z2150 105),Z2796⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3864,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1487,Z2346,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,(R u36 Z1707 36),(R (R Z2458 u44 44) u64 64),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3352,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z987,(R (R Z4093 u32 32) u96 96),Z987,Z987⟩,(R Z1772 u3 3),Z2544⟩,⟨⟨Z503,Z3577,Z503,Z503⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2682⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R Z2221 u123 123),Z2840⟩,⟨⟨Z858,Z4018,Z858,Z858⟩,Z1534,Z2379,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3413,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u117 Z1034 117),Z4122,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1852,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3611,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1225 57),(R u36 Z2028 36),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R Z2298 u41 41),(R Z2883 u64 64)⟩,⟨⟨(R Z894 u66 66),Z4037,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1579,Z2398,Z3225⟩⟩,⟨⟨⟨Z424,Z3456,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4140,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z586,Z3666,Z586,Z586⟩,(R Z1295 u58 58),(R u121 (R u105 Z2109 105) 121),(R u117 Z2782 117)⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1453,Z2332,Z2908⟩,⟨⟨Z929,Z4055,Z929,Z929⟩,(R u105 (R u65 Z1675 65) 105),Z2425,Z3291⟩⟩,⟨⟨⟨Z460,Z3519,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1951 70),(R u36 Z2657 36)⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),Z2161,Z2811⟩,⟨⟨(R u1 Z800 1),Z3874,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2357,Z3097⟩,⟨⟨Z959,Z4074,Z959,Z959⟩,Z1727,Z2466,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z4080,Z969,Z969⟩,(R Z1744 u66 66),Z2484⟩,⟨⟨(R Z472 u66 66),Z3546,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1127 7),(R u7 Z1967 7),Z2662⟩,⟨⟨(R u6 Z638 6),Z3741,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2823⟩,⟨⟨(R u1 Z809 1),Z3879,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2365,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,(R (R Z4099 u32 32) u96 96),Z995,Z995⟩,(R (R Z1795 u67 67) u100 100),Z2560⟩,⟨⟨Z516,Z3589,Z516,Z516⟩,Z1176,(R u71 Z2002 71),(R Z2694 u100 100)⟩,⟨⟨(R u70 Z674 70),Z3767,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,Z2261,(R u117 Z2846 117)⟩,⟨⟨Z872,Z4024,Z872,Z872⟩,Z1550,Z2385,Z3198⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1043 117),Z4128,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1880,Z2600⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,(R u57 Z1234 57),(R (R Z2060 u72 72) u100 100),Z2765⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),Z2304,Z2888⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,(R Z1585 u96 96),Z2410,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3707,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u117 Z2787 117)⟩,⟨⟨Z766,Z3854,Z766,Z766⟩,(R (R Z1476 u89 89) u125 125),Z2337,(R u57 Z2925 57)⟩,⟨⟨Z939,Z4061,Z939,Z939⟩,(R u36 Z1695 36),Z2433,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4084,Z976,Z976⟩,(R u36 Z1748 36),(R u57 Z2490 57)⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R u36 Z2666 36)⟩,⟨⟨(R u6 Z647 6),Z3750,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R u105 Z2198 105),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2369,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4114,Z1001,Z1001⟩,(R u36 Z1803 36),(R Z2567 u58 58)⟩,⟨⟨(R Z524 u67 67),Z3596,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1193,Z2011,(R Z2699 u100 100)⟩,⟨⟨Z682,Z3775,Z682,Z682⟩,Z1404,(R Z2270 u100 100),Z2857⟩,⟨⟨Z878,Z4029,Z878,Z878⟩,(R Z1559 u32 32),Z2389,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3434,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4132,Z1057,Z1057⟩,(R u117 Z1890 117),(R Z2615 u59 59)⟩,⟨⟨Z569,Z3653,Z569,Z569⟩,Z1275,(R u121 (R u105 Z2096 105) 121),Z2770⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R u105 Z2313 105),Z2896⟩,⟨⟨Z916,Z4047,Z916,Z916⟩,(R u1 Z1650 1),Z2414,Z3247⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3505,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),(R u36 Z2650 36)⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,(R Z1321 u122 122),(R u105 Z2145 105),Z2792⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3861,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R (R Z1480 u89 89) u125 125),Z2342,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z948 u67 67),Z4066,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1701,Z2439,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3339,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z981,Z4089,Z981,Z981⟩,(R u36 Z1754 36),(R u57 Z2503 57)⟩,⟨⟨(R Z495 u3 3),Z3572,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1150 71),Z1979,Z2677⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u105 Z2209 105),Z2837⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,(R Z1530 u96 96),Z2376,Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3408,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1006,Z4119,Z1006,Z1006⟩,(R (R u36 Z1823 36) u44 44),Z2586⟩,⟨⟨Z529,Z3606,Z529,Z529⟩,(R (R Z1213 u72 72) u96 96),(R u36 Z2022 36),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2276,Z2863⟩,⟨⟨Z886,Z4033,Z886,Z886⟩,Z1575,Z2394,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3443,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1071 6),Z4137,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1905,Z2626⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,(R Z1292 u58 58),(R u121 (R u105 Z2104 105) 121),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3829,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1450,Z2329,Z2902⟩,⟨⟨Z925,Z4052,Z925,Z925⟩,(R Z1661 u41 41),Z2420,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z453,Z3512,Z453,Z453⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,Z1339,(R u105 Z2152 105),Z2797⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,Z1488,Z2348,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z952,Z4070,Z952,Z952⟩,Z1710,(R Z2459 u64 64),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,(R (R Z4094 u32 32) u96 96),Z988,Z988⟩,Z1784,Z2545⟩,⟨⟨Z506,Z3578,Z506,Z506⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2684⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,Z2252,Z2841⟩,⟨⟨Z860,(R (R Z4019 u32 32) u96 96),Z860,Z860⟩,Z1545,Z2380,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z368,Z3415,Z368,Z368⟩,⟨Z1035,Z4123,Z1035,Z1035⟩,Z1857,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3613,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1226 57),(R Z2035 u8 8),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R Z2299 u41 41),(R Z2884 u64 64)⟩,⟨⟨(R Z896 u66 66),Z4038,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1581 u96 96),Z2399,Z3231⟩⟩,⟨⟨⟨Z425,Z3469,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4141,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,Z1306,(R u105 Z2112 105),(R u117 Z2783 117)⟩,⟨⟨Z746,Z3837,Z746,Z746⟩,Z1454,Z2333,Z2909⟩,⟨⟨Z931,Z4056,Z931,Z931⟩,(R u65 Z1679 65),Z2427,Z3292⟩⟩,⟨⟨⟨Z463,Z3521,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1952,Z2658⟩,⟨⟨(R Z631 u69 69),Z3733,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1347 u59 59),(R Z2169 u122 122),Z2812⟩,⟨⟨(R u1 Z802 1),Z3875,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2358,Z3098⟩,⟨⟨Z962,Z4075,Z962,Z962⟩,Z1736,Z2468,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z4081,Z973,Z973⟩,(R (R Z1745 u66 66) u100 100),Z2485⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u36 Z2663 36)⟩,⟨⟨(R u6 Z641 6),Z3743,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2824⟩,⟨⟨(R u1 Z811 1),Z3880,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2366,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,(R (R Z4100 u32 32) u96 96),Z998,Z998⟩,(R (R Z1796 u67 67) u100 100),(R Z2562 u58 58)⟩,⟨⟨Z519,Z3591,Z519,Z519⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2003 71),(R Z2696 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3769,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1396 u32 32),Z2262,(R u117 Z2847 117)⟩,⟨⟨Z873,Z4025,Z873,Z873⟩,Z1552,Z2386,Z3199⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3427,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1045 117),Z4129,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u117 Z1881 117),Z2606⟩,⟨⟨Z559,Z3644,Z559,Z559⟩,(R u57 Z1235 57),(R (R Z2062 u72 72) u100 100),Z2766⟩,⟨⟨(R u71 Z717 71),Z3818,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u105 Z2307 105),Z2890⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1640,Z2411,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z434,Z3495,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u117 Z2788 117)⟩,⟨⟨Z769,Z3858,Z769,Z769⟩,(R (R Z1477 u89 89) u125 125),Z2339,(R u57 Z2927 57)⟩,⟨⟨Z942,Z4062,Z942,Z942⟩,(R u36 Z1696 36),Z2434,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4086,Z977,Z977⟩,(R u36 Z1749 36),(R u57 Z2496 57)⟩,⟨⟨Z487,Z3568,Z487,Z487⟩,(R u71 Z1144 71),(R u7 Z1976 7),(R u36 Z2667 36)⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2200 105),(R u117 Z2834 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3884,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2371,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4115,Z1002,Z1002⟩,(R u36 Z1806 36),Z2579⟩,⟨⟨(R Z526 u67 67),Z3598,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1196,(R u36 Z2016 36),(R u117 Z2729 117)⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,Z1405,(R Z2271 u100 100),Z2859⟩,⟨⟨Z880,Z4030,Z880,Z880⟩,Z1571,Z2390,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3437,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4133,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u117 Z1892 117),(R Z2616 u59 59)⟩,⟨⟨Z574,Z3654,Z574,Z574⟩,Z1277,(R u121 (R u105 Z2098 105) 121),Z2771⟩,⟨⟨(R u71 Z726 71),Z3826,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R u105 Z2315 105),Z2897⟩,⟨⟨(R Z919 u3 3),Z4048,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u1 Z1653 1),Z2415,Z3257⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3508,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),Z2651⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,Z1322,(R u105 Z2147 105),Z2793⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3862,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1481,Z2343,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z949 u67 67),Z4067,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u36 Z1704 36),Z2450,(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3341,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z982,(R (R Z4091 u32 32) u96 96),Z982,Z982⟩,Z1760,(R Z2511 u53 53)⟩,⟨⟨(R Z496 u3 3),Z3574,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2678⟩,⟨⟨Z656,Z3758,Z656,Z656⟩,Z1379,(R u105 Z2211 105),Z2838⟩,⟨⟨Z854,Z4016,Z854,Z854⟩,(R Z1531 u96 96),Z2377,Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3410,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1015,Z4120,Z1015,Z1015⟩,(R (R u36 Z1824 36) u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z530,Z3608,Z530,Z530⟩,(R u57 Z1220 57),(R u36 Z2023 36),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2280,(R Z2880 u64 64)⟩,⟨⟨Z889,Z4034,Z889,Z889⟩,Z1576,Z2395,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3445,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,(R Z1293 u58 58),(R u121 (R u105 Z2106 105) 121),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1451,Z2330,Z2906⟩,⟨⟨Z926,Z4053,Z926,Z926⟩,(R u65 Z1670 65),Z2422,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z457,Z3515,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1949 70),(R u36 Z2655 36)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,(R Z1344 u59 59),Z2154,Z2805⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2351,Z3095⟩,⟨⟨Z953,Z4071,Z953,Z953⟩,(R Z1718 u2 2),(R (R Z2460 u44 44) u64 64),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,(R (R Z4095 u32 32) u96 96),Z990,Z990⟩,Z1786,Z2547⟩,⟨⟨Z507,Z3579,Z507,Z507⟩,Z1158,(R u71 Z1997 71),Z2686⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2255,(R u117 Z2843 117)⟩,⟨⟨Z863,Z4021,Z863,Z863⟩,Z1546,Z2382,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1037 117),Z4124,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1863,(R Z2593 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3620,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1229 57),Z2045,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3791,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u96 96),Z2300,(R Z2885 u64 64)⟩,⟨⟨(R Z897 u66 66),Z4039,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1582 u96 96),Z2401,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z427,Z3470,Z427,Z427⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨Z592,Z3684,Z592,Z592⟩,Z1307,Z2117,(R u117 Z2784 117)⟩,⟨⟨Z752,Z3839,Z752,Z752⟩,Z1456,Z2334,Z2910⟩,⟨⟨Z933,Z4057,Z933,Z933⟩,(R u105 (R u65 Z1681 65) 105),Z2429,Z3293⟩⟩,⟨⟨⟨Z466,Z3522,Z466,Z466⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1958,(R u36 Z2659 36)⟩,⟨⟨(R Z632 u69 69),Z3735,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1348 u59 59),Z2170,Z2813⟩,⟨⟨(R u1 Z804 1),Z3876,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2359,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z964,Z4076,Z964,Z964⟩,(R (R Z1741 u66 66) u100 100),Z2472,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3327,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z974,Z4082,Z974,Z974⟩,Z1746,Z2486⟩,⟨⟨Z478,Z3563,Z478,Z478⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R u36 Z2664 36)⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z821 65),Z3881,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2367,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R (R Z4101 u32 32) u96 96),Z999,Z999⟩,(R u36 Z1800 36),(R Z2563 u58 58)⟩,⟨⟨(R Z521 u67 67),Z3593,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2004 71),(R Z2697 u100 100)⟩,⟨⟨(R u70 Z677 70),Z3773,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u32 32),Z2265,Z2849⟩,⟨⟨Z875,Z4026,Z875,Z875⟩,Z1553,Z2387,Z3200⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3430,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1048 117),Z4130,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u117 Z1884 117),Z2607⟩,⟨⟨Z562,Z3651,Z562,Z562⟩,Z1269,(R (R Z2063 u72 72) u100 100),Z2767⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,(R u105 Z2309 105),Z2891⟩,⟨⟨Z911,Z4045,Z911,Z911⟩,(R u1 Z1644 1),Z2412,Z3245⟩⟩,⟨⟨⟨Z437,Z3500,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),Z2648⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2142 u41 41) u58 58),Z2790⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,(R Z1478 u125 125),Z2340,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z945 u67 67),Z4063,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1698,Z2435,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3335,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z979,Z4087,Z979,Z979⟩,(R u36 Z1751 36),(R u57 Z2497 57)⟩,⟨⟨Z490,Z3569,Z490,Z490⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2674⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z2201,(R u117 Z2835 117)⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,(R Z1528 u96 96),Z2372,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,(R u36 Z1812 36),Z2580⟩,⟨⟨Z527,Z3599,Z527,Z527⟩,Z1202,(R u36 Z2017 36),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R Z2273 u100 100),Z2860⟩,⟨⟨Z882,Z4031,Z882,Z882⟩,Z1572,Z2392,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3439,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1067 6),Z4134,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u117 Z1895 117),(R Z2618 u59 59)⟩,⟨⟨Z575,Z3656,Z575,Z575⟩,Z1286,(R u121 (R u105 Z2100 105) 121),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3827,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u105 Z2320 105),Z2899⟩,⟨⟨(R Z921 u3 3),Z4049,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u1 Z1656 1),Z2416,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3509,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),Z2652⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,Z1330,(R u105 Z2148 105),Z2794⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3863,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1486,Z2345,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z950 u67 67),Z4068,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u36 Z1705 36),(R (R Z2456 u44 44) u64 64),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3351,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z986,(R (R Z4092 u32 32) u96 96),Z986,Z986⟩,Z1763,Z2541⟩,⟨⟨(R Z500 u3 3),Z3575,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2680⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z2214,Z2839⟩,⟨⟨Z856,Z4017,Z856,Z856⟩,(R Z1533 u96 96),Z2378,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3412,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4121,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R u36 Z1825 36) u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z533,Z3610,Z533,Z533⟩,(R u57 Z1223 57),Z2025,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R Z2297 u41 41),(R Z2881 u64 64)⟩,⟨⟨(R Z892 u66 66),(R (R Z4035 u32 32) u96 96),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1578,Z2396,Z3211⟩⟩,⟨⟨⟨Z421,Z3446,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4139,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,(R Z1294 u58 58),(R u121 (R u105 Z2107 105) 121),(R u117 Z2781 117)⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,Z1452,Z2331,Z2907⟩,⟨⟨Z928,Z4054,Z928,Z928⟩,(R u65 Z1673 65),Z2424,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4162,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1950 70),Z2656⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),Z2158,Z2806⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2353,Z3096⟩,⟨⟨Z954,Z4073,Z954,Z954⟩,Z1725,(R (R Z2461 u44 44) u64 64),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,(R (R Z4096 u32 32) u96 96),Z992,Z992⟩,Z1789,Z2548⟩,⟨⟨Z510,Z3583,Z510,Z510⟩,Z1163,(R u71 Z1999 71),Z2688⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2256,(R u117 Z2844 117)⟩,⟨⟨(R Z866 u2 2),Z4022,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1547,Z2383,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3422,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1039 117),Z4125,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨(R Z553 u44 44),Z3623,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1231 57),Z2051,Z2753⟩,⟨⟨(R u7 Z704 7),Z3792,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u96 96),(R Z2301 u41 41),Z2886⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,(R Z1583 u96 96),Z2404,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z428,Z3472,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,Z1309,Z2135,(R u117 Z2785 117)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3840,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1457,Z2335,Z2911⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,(R u105 (R u65 Z1684 65) 105),Z2430,Z3295⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3524,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,Z1353,Z2188,Z2814⟩,⟨⟨(R u1 Z806 1),Z3877,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2361,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z966,(R (R Z4077 u32 32) u96 96),Z966,Z966⟩,(R (R Z1742 u66 66) u100 100),Z2482,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
