import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2455914 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 105563317338136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557187757) (lf 14967070927)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 15705210986) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1612349146651181126)) (node (node (lf 118208171548823) (lf 3195245) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 12175328519692063703115) (lf 139104127639781)) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 118761551593620) (lf 136356019618006))) (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 140752388292768)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 1017924579749298371) (lf 9076870067985174806694)) (node (node (lf 101715094462613) (lf 3408249) (lf 101715094462613) (lf 101715094462613)) (lf 12148170915) (lf 7315497035) (lf 61030076833839)) (node (node (lf 14966579355) (lf 1105992) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 122609976533143) (lf 1153058410315055288))) (node (node (node (lf 40134926082057) (lf 3391779) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 138550545711156) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 516127) (lf 15369789635)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 1630279) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 6376005711) (lf 16040960209)) (node (node (lf 10805813401) (lf 16912539772) (lf 10805813401) (lf 10805813401)) (lf 103916399648939) (lf 1117012018962530456) (lf 7449862207))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 126456722931776) (lf 128105521225897) (lf 128105521225897)) (lf 11806208974138999439392) (lf 128108474425509)) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 1035945575865442438) (lf 1062978719843958954)) (node (node (lf 1946378261) (lf 1089608) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 16040714439) (lf 1153052362330144944)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 122060489179290) (lf 3162371)))) (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 122610245099727)) (node (node (lf 927837191354318982) (lf 3178813) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 125358687682646) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 1612349146650951718)) (node (node (lf 963857191877664902) (lf 3285391) (lf 963857191877664902) (lf 963857191877664902)) (lf 7084346957107568115856) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 118761551593620) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 1859683)) (node (node (lf 3422740499) (lf 3490121) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 6241755205) (lf 7449927727)) (node (node (lf 8191210140627843104918) (lf 14362402902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120764056) (lf 1108004270018969750) (lf 68726792364093))) (node (node (node (lf 756683911430455428) (lf 3309861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 117660227125306) (lf 26940786663433) (lf 26940786663433)) (lf 105565935583390) (lf 15504007331)) (node (node (lf 10182836931262867980292) (lf 3539287) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449485359) (lf 56630151028807) (lf 13355929156955920744490)) (node (node (lf 120407194837147) (lf 1089553) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 6375989319) (lf 16040927409)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 52233044189211) (lf 7382745150))) (node (node (node (lf 253969) (lf 3375413) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 1736776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 130307766132901)) (node (node (lf 7822230220957885309060) (lf 3457381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040583343) (lf 12101424440460528091144) (lf 59930565189709)) (node (node (lf 4093911069) (lf 14362386518) (lf 4093911069) (lf 4093911069)) (lf 4362543157) (lf 1513254010252525584) (lf 1153051262549885104)) (node (node (lf 15235113123) (lf 15302008932) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 68725718605853) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 17248805081)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 138552827412566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 135805324288199)) (node (node (lf 13745439023113) (lf 3359091) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 129207314800843) (lf 16980484301)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 47834326425623) (lf 136905775456473))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 12080185396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592303) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218155) (lf 125907840311491) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782372) (lf 13758980293) (lf 16040943791)) (node (node (lf 10625473221738958618640) (lf 15301927012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638710399019) (lf 119311441764505) (lf 1711436585126035516))) (node (node (node (lf 237573) (lf 3375401) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 128655343566906) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260913) (lf 59930162520101)) (node (node (lf 117108257235091) (lf 3195229) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 98531217821735768159698950) (lf 130307900334251)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 14027448523) (lf 15906709713)) (node (node (lf 6644080675) (lf 12483436602) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 12765570287955625001034) (lf 141304224751809))) (node (node (node (lf 647175) (lf 3506485) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 15435874376) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 1062977070778040484)) (node (node (lf 2080579607) (lf 3424615) (lf 2080579607) (lf 2080579607)) (lf 35737416605737) (lf 1663051) (lf 68726792429645)) (node (node (lf 6241624093) (lf 15301910628) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 6107619411) (lf 203416228479026)) (node (node (lf 55528088969251) (lf 15704662122) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311925) (lf 6376087639) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3358995) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 17248805025)) (node (node (lf 1450129) (lf 3359043) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 9076870068535266394278)) (node (node (lf 10330428896601853558792) (lf 3506547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 417811) (lf 1053962173398212802) (lf 9298226494919463764140)) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 1540278906820018198) (lf 141303956054201))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 516155) (lf 7181459523)) (node (node (lf 10403111059) (lf 3260753) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 1026932878448541828) (lf 1925227)) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 15906480325) (lf 131407411994799)) (node (node (lf 106113677910169) (lf 15704580202) (lf 106113677910169) (lf 106113677910169)) (lf 11584825526706189451290) (lf 16711885013) (lf 17181941948))) (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 14228652096) (lf 128104447402149) (lf 128104447402149)) (lf 96716463925156082222497824) (lf 1603336999258325028)) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 127008023109831) (lf 129207851638955)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 13893198023) (lf 17248886993)) (node (node (lf 87650737709102135901454371) (lf 1187912) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 12765570287405265141786) (lf 2105593))) (node (node (node (lf 1302673) (lf 3424567) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 14363033686) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 1892455)) (node (node (lf 5838725143) (lf 3359083) (lf 5838725143) (lf 5838725143)) (lf 11879702701) (lf 58829979639883) (lf 15906726117)) (node (node (lf 10805813397) (lf 15704563818) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 6107586579) (lf 16510632114)) (node (node (lf 55528894308389) (lf 16912621692) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 6376054863) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 10201137176) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 14967070879)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 16644735096) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 1612349146651181094)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 11879686313) (lf 120410416455883) (lf 130307900350669)) (node (node (lf 2214846491) (lf 139271) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 14497259668) (lf 2039929))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 125355600674856) (lf 2751782947) (lf 2751782947)) (lf 9298023808194401632412) (lf 140752388227232)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 15638257893)) (node (node (lf 88520954912905) (lf 3424633) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 5436448837) (lf 7449960527)) (node (node (lf 12819095703) (lf 1736711) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 1108007568621101254) (lf 1121531562716496056))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 15369789603)) (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 47833655337027) (lf 61030076801067)) (node (node (lf 10404369013426501156891) (lf 1089543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447573) (lf 7449747535) (lf 16040960177)) (node (node (lf 12953329821) (lf 10200743953) (lf 12953329821) (lf 12953329821)) (lf 103916399648923) (lf 1794139) (lf 901214))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 128655746220096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 130307497681093)) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 40136939708425) (lf 1071985919098699946)) (node (node (lf 4093878299) (lf 1736709) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 16040845519) (lf 1071986469257216176)) (node (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 14698496154) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 125354526933016) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021045) (lf 122610245099679)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 126458199326806) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 13208364209366475784230)) (node (node (lf 963857191810515078) (lf 3309935) (lf 963857191810515078) (lf 963857191810515078)) (lf 1466419) (lf 129207314784459) (lf 16980484325)) (node (node (lf 4228112411) (lf 10200743943) (lf 4228112411) (lf 4228112411)) (lf 66524816023593) (lf 1761367) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3473689) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 138549740404776) (lf 6912548903) (lf 6912548903)) (lf 4362592315) (lf 6913040483)) (node (node (lf 5570224147) (lf 3539273) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 11953832472922519257092) (lf 15638257833)) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 1318945) (lf 14630469639) (lf 1318945) (lf 1318945)) (lf 1116994424494424216) (lf 1108007568553853078) (lf 208915598770268))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 105565935485086) (lf 15772442819)) (node (node (lf 10182836931263069331460) (lf 3359067) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 3154468903) (lf 56630687899719) (lf 13355938164155175485482)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 7449731143) (lf 17248936113)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 51133398278219) (lf 7382745150))) (node (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 14362001480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 128108474179749)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 1477220814650114056) (lf 59930565189677)) (node (node (lf 6241394717) (lf 14630469637) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 14027448525) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 15435874321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 1567303803656044572) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 14967054497)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570650179) (lf 135805324288167)) (node (node (lf 18143619768329) (lf 3391859) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 129207314768067) (lf 16980484269)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 52232641372183) (lf 136905775456441))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14228553780) (lf 96218610196643) (lf 96218610196643)) (lf 532543) (lf 7181492323)) (node (node (lf 10134659219) (lf 3359055) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 125908377182403) (lf 136904835899561)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782356) (lf 15906480331) (lf 16040911055)) (node (node (lf 10625612834976808796176) (lf 15435874311) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 11584834534455804051498) (lf 16711885015) (lf 141304224653501))) (node (node (node (lf 630789) (lf 3408169) (lf 630789) (lf 630789)) (node (lf 10920724715757726105608) (lf 136351925076026) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356260897) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 118211393151171) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 4228325415) (lf 14027448519) (lf 15906709681)) (node (node (lf 2886000675) (lf 12885426193) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 12765570287955625000986) (lf 2105597))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 15704342600) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 1044961022799544484)) (node (node (lf 47830836387863) (lf 3457383) (lf 47830836387863) (lf 47830836387863)) (lf 11215841098488869093392) (lf 50032947060803) (lf 68726792429613)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 4362543129) (lf 5839151171) (lf 2023651)) (node (node (lf 55528894275619) (lf 16643981329) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 52232909938719) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3391763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 11274879016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 14564335777)) (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 138553095848026) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 8781695141208057757862)) (node (node (lf 10330428900450345598984) (lf 3539315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840803) (lf 1679437) (lf 1957999)) (node (node (lf 14966595743) (lf 12885426183) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 1540282755446259734) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 126455917625396) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341807) (lf 7181459491)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 1026937276495052932) (lf 61030211084387)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447603) (lf 1062963875027697860) (lf 1076488969238724782)) (node (node (lf 10805829785) (lf 16643981319) (lf 10805829785) (lf 10805829785)) (lf 11584834533905444192282) (lf 14564368537) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 117660629778496) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568176) (lf 13134568224772871192612)) (node (node (lf 117108525703317) (lf 3293535) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 963883583311200390) (lf 1071986469458690250)) (node (node (lf 981871590655615122) (lf 12885426181) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 14966972619) (lf 17248886961)) (node (node (lf 11208532131) (lf 1736721) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 122610245001371) (lf 17249018049))) (node (node (node (lf 1433745) (lf 3473719) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 14631469146) (lf 96218878664867) (lf 96218878664867)) (lf 7121298999747529801888) (lf 61029808365607)) (node (node (lf 84023517438318590189256710) (lf 3391851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 58829979607107) (lf 16980484331)) (node (node (lf 12684894365) (lf 16643981317) (lf 12684894365) (lf 12684894365)) (lf 8120639513) (lf 12470404365078690807826) (lf 16712130791)) (node (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 6376054815) (lf 3547567))))) (node (node (node (node (node (lf 286727) (lf 3244301) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 14228324376) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 14967038159)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 16913170556) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 13208364209366475784230)) (node (node (lf 711652314142883974) (lf 3342701) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460909) (lf 129206509478091) (lf 130307900350637)) (node (node (lf 2214846487) (lf 1187847) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 118761551593620) (lf 3080313))) (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 1153043564894748832)) (node (node (lf 5570207763) (lf 3408201) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 136904835916005)) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (lf 12550824099) (lf 6241787981) (lf 7449960495)) (node (node (lf 14966579351) (lf 1736839) (lf 14966579351) (lf 14966579351)) (lf 864792845361676440) (lf 999917878962077846) (lf 1153058409375531192))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 12482838586) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 15772475619)) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 56629748359235) (lf 13355938164705535475786)) (node (node (lf 87421711769747) (lf 139269) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 6375989323) (lf 17248936169)) (node (node (lf 12953329817) (lf 10201735192) (lf 12953329817) (lf 12953329817)) (lf 103916399583387) (lf 52233044189267) (lf 901182))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 125909316706469)) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226791) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 6241361947) (lf 1736837) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 8781650092566125297862) (lf 1153052362329948336)) (node (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 122060489179290) (lf 3195139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 126454038577176) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 1004422578034032798)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 128657222615126) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 128108608643271)) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (lf 434227) (lf 120410416439491) (lf 15906676941)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 66524816023577) (lf 52232641470535) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 102266661453876) (lf 6912532515) (lf 6912532515)) (lf 35738356244511) (lf 7181475939)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 11953940561512599404548) (lf 136904835915945)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 7315628109) (lf 16040943847)) (node (node (lf 35736342749209) (lf 14630838362) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120665752) (lf 14564384981) (lf 208915598770236))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 125356808634426) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015844126878) (lf 15772442787)) (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 56630687883331) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 7449862223) (lf 16040730801)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 51133398278171) (lf 17249050873))) (node (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 14630469704) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 130307497435301)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 1450033) (lf 1477224663142154248) (lf 68726792478797)) (node (node (lf 4093878293) (lf 14630821978) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 1712335) (lf 811059)) (node (node (lf 1351717) (lf 15436226662) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 1567320846287601692) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 17248805073)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 131407143297191)) (node (node (lf 18143619751945) (lf 3424627) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 981897982156300482) (lf 139104127590605)) (node (node (lf 10805829787) (lf 12080701492) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 1540282755446358086) (lf 136905775325369))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 117659824472116) (lf 127004935774371) (lf 127004935774371)) (lf 4362592303) (lf 6913024067)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 125908377247941) (lf 16712016041)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 14027432133) (lf 16040911023)) (node (node (lf 88521357631641) (lf 15436144742) (lf 88521357631641) (lf 88521357631641)) (lf 11584834534455804051482) (lf 14564384921) (lf 17181941996))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 138550948364346) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356162593) (lf 1603340847750594628)) (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 127007486173379) (lf 131407411962027)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 3825524759) (lf 14966989007) (lf 17248919761)) (node (node (lf 3422871587) (lf 12886089792) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 12765570287955624935450) (lf 17249050817))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 16643981384) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 1062975421309026468)) (node (node (lf 5838675991) (lf 3506535) (lf 5838675991) (lf 5838675991)) (lf 11215908654132681342992) (lf 58829979623499) (lf 13429720636300764741676)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 8120705081) (lf 5839151123) (lf 2023603)) (node (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 6376087631) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 14228455464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 140752388292816)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 9076843046387410583718)) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840787) (lf 5167996997) (lf 7449960551)) (node (node (lf 10671579287) (lf 12886007872) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 12617996332616565440534) (lf 1153058410315186392))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 128654940913716) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4228341791) (lf 15504023779)) (node (node (lf 12013756563) (lf 3277139) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 8412670172895966150788) (lf 61030211084363)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 1695823) (lf 16040960233)) (node (node (lf 12953329823) (lf 16644104312) (lf 12953329823) (lf 12953329823)) (lf 105016045559979) (lf 136903762026649) (lf 16980476092))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 119859653066816) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568160) (lf 1603340847750348836)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 1035941177349128326) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 12885991488) (lf 1286173) (lf 1286173)) (lf 1396149973103820838) (lf 16040714443) (lf 15638077617)) (node (node (lf 11476967587) (lf 1736849) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 14899962058) (lf 17249018049))) (node (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 15302557796) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 56631493189671)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 12175256455500821782594) (lf 15906726093)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 119311307415701) (lf 16712130775)) (node (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714830349899919622172) (lf 12913148743045081579550) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 117657945423896) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 14967038111)) (node (node (lf 1695919) (lf 3522875) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1612345298024710182)) (node (node (lf 963853893275631750) (lf 3162479) (lf 963853893275631750) (lf 963853893275631750)) (lf 12953460905) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 14295793812) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3375385) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 128654135607336) (lf 3154452519) (lf 3154452519)) (lf 9298023808193998979228) (lf 140751985574048)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 136354877866086) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 128108608659625)) (node (node (lf 119309428007061) (lf 3473785) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 7315529805) (lf 7449927759)) (node (node (lf 14966841503) (lf 14362001415) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764072) (lf 1108007568621101206) (lf 2072701))) (node (node (node (lf 684626317392527492) (lf 3227941) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 14228602938) (lf 22542605918217) (lf 22542605918217)) (lf 105565935583406) (lf 15504007363)) (node (node (lf 10182728842672787832836) (lf 3490135) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228259887) (lf 47834058006599) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 7449731147) (lf 16040927441)) (node (node (lf 7084274890716363292816) (lf 11274616849) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911276715) (lf 52233044189259) (lf 770110))) (node (node (node (lf 918828892453732484) (lf 3309873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 130307766132933)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 12101424440460528091144) (lf 68726792478821)) (node (node (lf 2214830101) (lf 14362001413) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 1712209) (lf 1153052362061512880)) (node (node (lf 12013887651) (lf 15301640209) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 68725718605901) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 128653061865496) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 14967054545)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 136353804124246) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 135805726957799)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 129206509461699) (lf 15906676909)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 52232641470487) (lf 141303956300009))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 105565196386356) (lf 6912598055) (lf 6912598055)) (lf 4362592315) (lf 6778806339)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 138555109113976) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 16712016101)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 14027432139) (lf 16040943823)) (node (node (lf 35736342732825) (lf 15301640199) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 136903762043093) (lf 208915598639164))) (node (node (node (lf 630801) (lf 3309863) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 126456320278586) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1581121) (lf 1876069)) (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 56630687948871) (lf 131407546245291)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 100949364644900102929465414) (lf 17248919785)) (node (node (lf 3422855203) (lf 12482723857) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 52232909905947) (lf 17249050873))) (node (node (node (lf 385031) (lf 3473717) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 15301640264) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 1062977070778040516)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 1477224663142137864) (lf 68726792478765)) (node (node (lf 6241361941) (lf 15301640197) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 1712333) (lf 679987)) (node (node (lf 29139809902627) (lf 15704342545) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 1826911) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 14966988961)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 128657491050586) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 9076870068535266394310)) (node (node (lf 10330428900450345598996) (lf 3473779) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 417827) (lf 1053955576194228418) (lf 139104127590573)) (node (node (lf 10805829783) (lf 12482723847) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 1540282755446358038) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 4362592287) (lf 6913024035)) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (lf 15906250925) (lf 954875284410613892) (lf 1117020816129425576)) (node (node (lf 32437673631771) (lf 3441021) (lf 32437673631771) (lf 32437673631771)) (lf 11363464594523139899412) (lf 15906513101) (lf 131407411994831)) (node (node (lf 10805829789) (lf 15704342535) (lf 10805829789) (lf 10805829789)) (lf 11584834534455803985946) (lf 136903762043033) (lf 140754468831420))) (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 12885491776) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738221944865) (lf 1603340847750594596)) (node (node (lf 117110136283283) (lf 3162463) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 127008023044291) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 16040730831) (lf 15906513073)) (node (node (lf 3422904355) (lf 589841) (lf 3422904355) (lf 3422904355)) (lf 855786745484361882) (lf 12765561280206010400794) (lf 17249050817))) (node (node (node (lf 9961593105864873607174) (lf 3408183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 16912449608) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 1062977070777794724)) (node (node (lf 5838659603) (lf 3539303) (lf 5838659603) (lf 5838659603)) (lf 106114751783085) (lf 50033081278531) (lf 13429788191944845393964)) (node (node (lf 12684861595) (lf 15704342533) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 6107586627) (lf 1859763)) (node (node (lf 55528357437477) (lf 16912449553) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 6376087583) (lf 3482023)))) (node (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 117659019165736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 122060287901856)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 9076870068535266164902)) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 6241755211) (lf 61030076833871)) (node (node (lf 12819095707) (lf 589831) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 135804653084887) (lf 1153058410315186360))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 136351522422836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 516143) (lf 15772459235)) (node (node (lf 801725406134829203) (lf 3359063) (lf 801725406134829203) (lf 801725406134829203)) (lf 8707709976289488486564) (lf 1026937276964839556) (lf 61030211084331)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 5436465223) (lf 17248936173)) (node (node (lf 106113677893785) (lf 16912449543) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 16711884953) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238511067168) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 3342687) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 1035945575395639430) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 589829) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820822) (lf 14966972615) (lf 1153052362330144976)) (node (node (lf 12013838499) (lf 14362001425) (lf 12013838499) (lf 12013838499)) (lf 35738222026781) (lf 14899962010) (lf 2105537))) (node (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 15436775526) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 61029808136231)) (node (node (lf 118207768879251) (lf 3457387) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 12175328513094859710530) (lf 15906726061)) (node (node (lf 846764701413228692) (lf 16912449541) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953542169) (lf 14497259716) (lf 16577781975)) (node (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187765) (lf 14967070935) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2455914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eba456c0770e56205446e890a897b24b44564421893214c425e441f8842018420f4c298faa1ee420a87110f69309e19a833706ce0f642424bd38ade2f4a612c0bb0209105620b8414984714dc29a866e98431cd411c8698983f307c38a87b4983f2e3c3da4c1d838618825fdc4d917f5306e3bf801909ae1a5c34e87350475305e39a87668e2f1ed438a8717182d306631e8672982f019c20b87b8982b010408e4c13832e068c24045518aba15443b34c1185fe1132607c6050c3930362f78c0a96131cd45844c0b8e361f0a604c1c50259301e215845c980b0e043c44c0395e61e12600c2fd0ecd2ffe180826c8fe71fcc490878497fb243c4534bfb8e661a5a5fcc4970afd2fde3f9896f12e623945ea4bf592ee1b9c4b74bf38e362fc621987c497db0e6c3d04be587361e7a5e0c7fd11da1a1a5b5c5bf0f412d9649e88e296bb008c00f8b5c918724944614b5d8456094a596c93d117d24fe06e858291bf2c5c47148b9917225ca001c0f5000522e65ea896e9143084c358867090af18cc3f6c4cb0d01150631f87788007000c596897b070e139e0118021061a2d32268c2130d6218fc37c8670849b15045e0405387222e6a001c95311be000a028c39116c9000e00f8021165a25ec1bd80eb01e2139c4ad8bbb023a06ac0298051128a0094001893f0f12249c3fb8857114e09343e287c70a9a06cc41c883d0fc61fb440688a111722d742688be4849b008c00f842906b610e44ab83ff090211fc17683910499139e1bd896716d61dfc4b9843312ce014c4a28025003e1e245ae8927101a1fdc3f188a7116a1f143e387270bde15a44b185ad09ce169246bc92d11ad2dae4b3843316d5237e46f8bec97df0c7c1ff834897db1f7c4ad447b87220c1c23d44e78982139a46fcb2d01e203ac4b38bed0b5a258a40bc8df0fe301dc3f8881697db007c4bd837b0f12249c3fb88a712ce014c4a2802508661f143e38b6b0bde15343bf85a512e613045ae880d0fc622d45f2c56909cd2cb607a8b2c97c70f9c1da4b7b91da24f44514b798eee1b72596c967165a2de42d983670efa1e825bcc37317c52cb64b385b317ca259c0758b7912b62dec1ad877d004a008c00f85a90f42257c260839f129e2cb41294beb8bde2fa621987c697cf125c26e4be597c62de62198b7897c71f744ad4be1861a0cd25bcc96312ce1df40758b7897bf055c1eb4bdd8e1a019a5edc4130f71216e3fd885a97b31c9c3e14855924a21525ebc86906692f56012802316792f4e386876897671c445d94bd1957621b25e7c62b0d012f36315868697972ed44294bc98e521f12273c4e712bd2f1e1728088978b1aa43ce4bc39772223a5e0c5430f852efe44483fc977b0e543d04bbb905a1fe44948788977324d44354bb78efa16cc3d04bb5926a23925d9c71300cd2ec608e8baf92522eb6470882c97571df45884ba98fea248a418c92d10612e9e491892511212e960d3844a97471f1c2a687c497430c7c1e84833925e20ca5cfc5f1173b10a43e34b9b860e120a126c24d129d2e662f887c6972f0f843d74b958fee215a5c9c77110d224f44884b91895e15fa5c7c71700cd2e363568b8b873e1e7a5c4c5ef0f852e1e1838480970b24845c1c93512652e063be85b316ff1f743ce4b7d8b5e1e825bdc77d12c62de65b48b1096ef21d43fe885104a52dd61ca879e96e71c244344b718fe623ba5b7c5ef0b4d2db6590825296732ce442b4b5d928a24fc3e387c50a9a2d725b5c9630b5a169c5b4c5ef0f8d2d9e1ae8b35966a21d25b2c30709092d8e2d685a696c32bc41984b5f87b60eca5aec72900ed2d6e19a88738ff621ca5acc39f16af0c1c1354b558efa2d4e2d98b1c96a317bc3e54b4f92421e2220ac41500cd2d363c58921126a21ac19a4b4b87321e8a5a4c8e910dd2d1e319871d0d012d163408b43962e247a5a0caf30f152cfe2648680967b18ac32c4b3b914e2ce64878926966f16e43ce4b358ffa2c7a440c7fd11012cce2ca854b0f852cc61878b2f8046008419a4b219642215a596c4eb11522162595c6a50f3922a63fc88a896531c043db4b278e361f12592c3950fb61e7a591c6330ee12c863fb89270f152c7e48f878a95e31e2c578886a963b1f643ce4b1b861e0f9c1984b19861a0dac11583350d0e21a458bc93d11d92c563158656962712d42be834f0822103c0334b118b5e169a587c6730ce214e43878066961b19cc3388539096d2bf62b08afc96170a343714b098e660222583c72d0dc52c163bd8778960718b437386c4960318b43738ac50d8a2bfe49888f9927a23e257ec2e901112bee29982b100cd2be649e885095ef14cc3da4af58786177a579c8e515e324d44904aef81f203dc5734aed86ba1a0c575c87b15d3243c4794ae7845a08bc560cac100192b960f6867495c70f440d385de95c3055c2ef48e98fee23a256fc0f506bd2b76115835c95b719143bc4ad98dba1b8c15e853300cd2b5e407880380b61f9c4014ad5846e0baa569c7e100192b4632585130dc12b3e0068acd80b61f8449688009597247c384c93d10e91c1e384870700cd2b2618f83ff07a12b1e21c87c4958b0fc43d64ac38a1a1282560c0770fca24bc4074abf901e01da55ec7ab15771fd449b4ab9922224f448f4ab78936126436d4ab581ba1612559c3750f112ac61b78375145d) (q (ReplayFast.packedGroup 6 0x32de3ed8bbc996b1b642f24cb3861a30ac1b48cae996318cc38e8aba995f24dc43c835e995b035c1a5487f912e21fa61acc350f8932ae21c835e995302f40ac4ca78efe005c26b81050b55329638d86dc9947132c650c5950d02327e57488c4978b1dec5e24c9d8be2167264dc2350d312b6e3bf8ada99330c7c2a04c978be22fa2330c6610ef132562b88c3299271ff43c64c9186461de2647c63d04261a9c3394c8d81ea0dcc3fd84331917229c1af4c898c5a195a643c35b0d1120464088076990b132c2cc4b45968a1e12641c6a30cdd320638e87c298ff10e43e34aff95fe1b1a63ec5710ff531ee1f387ae98f303ac05f4c7784560d8257cc77104a62be44884b7d8efa2df263ac0dd02652af655e878698e7216c12b4c71861a0cc23fbc4c10fed31be0608c5c98db035c1a74c6b874e03741d64c5d8946161262cc1f916292d965b28874988f302c3b24c078daa0f5a601c5b717d92dc660586da959b1b9432a4abb84561a0a55cc22b0ee21a0c5b8891290f3249443c48f1924a23c24f8cb9d0901272632286da924710bc3e348a7918e238443e4895918224d4489480f83f20ce2400c38f0f151ff6596891e8ff703d42cb47f987b20cc23fbc71b0d011fd64e285bb13b91fce1cc879e8fc7300c32b47e18f1a2bcc32b47b38ee22ae43c54685885e1f1219dc37b0f11091e3fd889480bb01743f389f4848b017c3cc41f1861a01e6219835c80bf2aec473405d8fe627c431688e500ba27240fc89cd13ba01e402f834303e2275420989f90dce316432a41f193e2244c499805d13921f9c4fa8c4700f2017c12289c503f227341ec83670f16249c3fb88a712461fd444881f103ee2394316879913f2102c4e88c5d180e18b44c28947011606bc4ec8041100109161ec83670f16248c3fa8891123e1ff443a81f9139a18b43d9839313aa0cec1ec836703da1a14205876f13a210ac1ae824508b5017e3f389f5188e01744e4807906ce1e2c49387f7114e247c3fe887513ba07e44e6891303da27c431687e1138a03741c9834f13aa2764185831f00be2744215835f06ba16441238c5909d51f863f389f5188e01744e4807906ce1e2c49487f9105a247c3fe887503f227340f8891303da27c43168985128e31ac1a7830b00be15cc2ba80f506c2003456682470fc2046c3f18167101d31ae3f389f5188e01744e4807906ce1e2c49487f9105a030407a8acc9003319c00687e10fc6200402d86e918d312a432a4c67894a130c2754c638ae62b4a566c367023201044ec407993ba1f9c4fa8c470b1601744e481f9139a07b403c89c5071e1e2c48f89290ffa1fe443a882d159a0d241a8830b018203d41b0824702312b364ee8c470fce27d402e89c9126627c41ec8acd18c627e4632c6e70f61318e0f681f9139a162c03c89c5071e1e2c49487f9105a247c3fe88750826102c4ea89d113b20104631834d018203d408c4c638616318607a8c5f88560d7a566c3d900ba27240fc89cd188e27743f389f51266244c47289f10c5a317c209840b13aa27441c5878b12521fe44168c5d159a195437289898fa61ed203cc097012a01e44c480dd069a04a4191810a959b07e44e684a30a52161c06080dd159a271262ec57518b9317e3d989f0959b0e3c0fc89cd03e207dc4c289470116104c4ea89d90082129408e800d035e2b3262ec31d0ee11a160938685069d311e62389dc98b71f4c3df4c598946161a62bc22b0d0d2fce35487cd0f3d27b608d88ed90ea24f441347b393f21e6637387ac8d0b102c4e8807b862a1dc202fc30b0ee101760f68099012a1a144f6805d13ea1ab41368799073e275404d809917e61d9a02ec68513da07b404c809500f6017447686ab04ce088411a829104da27c432786ab06ce026c04c807b00f2017c02e8789123e1ff443a8c5713aa112c219835d0f8a0c2c18a871b13a21d8c3b387190f660f3a62bc8e50d5618b432a809b01321b9437387690faa27e2629c1af018a045a3f2c92f0fc92b5e56b807691db07b434289ed01320254355826704da08841b3878d123e24a43fe87f910ea22fc41689dd06ce26144a385bb0b5a27644e289e1094a03d41b0876f039e0c641868599001a273427187e10722046408d87e313aa06bc407c81d01911f9e2dc89dc8f2f0c341af468583da27c431686850f2e1e644fa8785123e1ff44768c53139a07cc0fd871d122623ec4c2894701161a0c34089d9098a13243e187c505a2064c03b880f0fce1f9442e88af001a0c4c21c877104ea15e462ac6cb0d8e148427e4c5393e21e5c1c889d5189f1c745f847978c5a026404a826304da08843cb89f50f0a247c3fe88ed1899312606283328d0b07b44f8862d013202544ec89dd0d0a27d4624836704c60884627868318a323b43fe891f0f09313e38e89f0989b1c743414c4993e218b40f689d913ba1a144fa878b123e1ff4476871d1891312e1ed845c98931a042658c478b5a2782342c09b013202542d785bd0d6a27844e2876704ce09b4265871b04420d9c1cc8685139a23cc18680f50fee21ec1b04c4587020c3c1ed83309887200402d4c418bde188a61fc4290f8930f61f88381187730c43d74abd957a248a61cc3870f1130de21483ce95a71f8c5694c3588520f642404c3389961652618c937185f1fd44918788985b1fcc4994c2b87e2) (ReplayFast.packedGroup 6 0x4c60d4aef80662bba573c03515cd33a601f8ce8994f004c6534ce58c5633925dbc63f176d314e1bf8c5297171acc5c54c218c923082273c36f09cd03ee01980fa85eb024417a4b078c8a2c1a179c09105e506ce04781b28363023c0d840c78042031a064c02101910806011820083fb008c0fe41ff804607fa118c035046112ae01284aa808b007c0224043803e010a065c021019515a6049856888931df422447bb8fa21eea665c39517dd30961c88d0297cf00fc5f344e18076309226dc03f09b5137e01f84de89bb00fc27044bb807e1372070c02d0975012601c8048805300a407040e580520392071c02901c5039e01480e68613026418441c7812e071a023c039008d2bf601f8afc820b00ec082410980760422083c03b020d08fe01e823e847700f411d410b8076042a25bc02d096d03a601480e8843f00ac10f423d807a08f2120c03d048112e601684b8897f00b425f421d8056087210cc02b0431086e015821a842f00ac10b4b0980523462472c53119951086016842090eb0194213482d961220b42378307134a277422184450112354441688e515062c241c88a33073a28142378367134a27742218445011214f4214856d10e92c26183882d134a277422184450112353453f8b090d561f7c6a74d4d8fbe3532472c8e5105a26944ee844312ca0e7c3bd83070fb61ad43d285bf008e09ac13681db0481239641689a513ba110c22280890fbe23941838d5196121aac6a7c56d0ecd352e26c86a09647188c30e81c50b81244e49a89131645239653f87df105a26944ee8443088a022429e84290ada352c5418d511a9a0e741c88a05146621d63e2830d060e29fc4ed896313461c6c3b387650f0e29a435886e51242247c53e8935127a18ac47288750caa1f1c1ae835f094a06440768ae69a9b26944ee882d08861114044856d060e10a46a68d4f0f8935461b7837b146628141ff81c500a1353e4ee89650e361c743b28d391501353620181c30909352e1cf8cfe9a931bec3db4d478ac615543b34d458ec2155c3b44d438a2217726a0c5110c8a1cdc36d490f86da2b7a47fc90f11fd2b5656a87889a7f10fc3e24bfb8efe2fea69ec33110db24944364d3b8efe1de2694c5f114f523ee49a88fa971b1dec5c64d0784fa0baa5dbc7030db614c43374ad59a1a2482499c1a107a121ae2b88a78905b1f7c6838d3d10d61f7c4ee89650f8617bc416840308ea100403388f38ade188a416ca69176e2a0c4358367073a28141c88a33060e34f461c87c508821f0c49488e1105a249c48788f3124224d448988fb12660c343ef89a513ba259424081ab038606f46a08ad51a7e29fc37287ab13ba259469d8d291501350618689a513b6258c4d189dd1a822a045848a7f0c662c8c341868109220d6c2648ae70186045a694c5ef0c662c8c36285c509e234a26a0c7310e5e022269fc7650ec215bc2b6825f00ce022413e82be9a7b1f7c683871b060e2edc541886b073a28141c88a331872248449a89330fbe27744b28d3d07b2100c20087ad00ce1b942b787649a7b1c6c18387df134a27744b28481038606f456a8a7f0e3a34ec5404ad58d561d9c29b87610ada019c04482b115a934ee69c876516f215bc14280669a731bf437f80669a0f3484542486b8fbe2edc54189a513ba2594183847d09060f641ff8405080610040e28a33150a019c023830d06de1e1c2b78921124e24d4487893310d623cc3d683311a0e1b940f686b10d561d941318a7d14fe1c6c11086510d0534de0b787ae901b203403b4d358a0a1b6a699c2b1052112b627684ef091212b2698c3f90f5d34be16a82d306b934b606283f9066534ae0b783329a53177453d4d2783ba0f3a404c05b11ba2022692c5f10ae216525dbc9dd12ca0e7c5db87dd0d6a0c1c23e848308061004033830714f20e7c3d285370e361f0c2f785f114f6186c2ee85330ed1348e30d87688a6f1d8429b8766976f1f741cf8bb69a4310143dc4d1f8efa16dc3d04d1d838612023f2c7e500192de65bc83ce913b247444e4d1b85160f3a683c47d1a0e09b23ddc4050f75345e38d87c11a2d346605a817501cd345e2cd84c10d3534560f181e1079d344e3bb863f0c86344614883ce9a1f03d45024d0d926a24cc3d64d0b845a18dc3414d09851a0f3a683c3d903da0cc2682c77d0f45340e1098bee9a0306f40aa81a899eb33d43404cff8d6a1e7a67ec6b30f3d33ee1ec87ac99f3143c2504cf78ae229ea67ac76b0b3133ce1eb83cf02ee2b625eec70f17b933c618a843907692c462ef85dd057a05dc57b80668893068c0d38b10888f1124041844699df132c3c287fd0b3533b62208ceb8bf61f1a674c4db0aa615843b14ce780c6019420e4ce58f0e2d0c3434ce3869a0d240be80e299c329441f08a62961b2c34016867299bf0dc466ec31508560d7266dc6b50fe53366489877095db18cc5764cd7840e19c25e3c03d178d3356357867699a716bc2c14ccd83f2333462c4cd1834616aa44ac62b0c5a2a9203dc07b112a1fea667cbcb04a52036496880c999b2d241984ccb8932145a46fc68111be1952664c02902fa2eca663c771112a1652662c029005a161a483c92d120d330e187833099831b9c3d54cbf8dca1eaa65ec22b0d1132ee07a8598917f24f445f859891cf24944734cb983f22c62659c4331965))) (q (ReplayFast.packedGroup 6 0x38d670a85869c57130c7154e33858e095270bce17036138c643683329c5f2e0c43b4bd197a231ea716cbd1066538ae2b985949a0b16dc6824e299c2a177a713c5590a2d386670c85dc9c4b1be43374e23926a1b82710c6a30c7a1c2c3384e1f955618b45504e1d8c9a1de270dc04109d538660d085e29c2f201c41e4e018082380270ac175016a00a2709c1750b0d384621c8e0f84561e1c5658d569c1b0c3c1f28d2a9c1714b44014e09898213b2624c30f07ca3122703c26f0db938161f487ad053a0eca701c43d08762afa700c24d0a9613b26ffc6f3125932ae18a8caa863b0ecc1db831d02812d9e1158b669bfb27340078013002223826fdc92111060ed42e487c69bf3010408d4df7906605026fac86d110937ce2f587ef11a537c600888cc9bdf00444884d659aca031a6f6c09f0aea165a00fc71d154d000e010801f000604621f1ccc307c62b3e0f78ace8af712cc2bf400b800e002c2bd46c38d8609da6f5cae910292cce2fc8b329bd3152c2ca4de78bf22f626d5c7b50f7236ac5884de58c5a28f26f1c8af157d3786318862f0fc9377e25186729bbb18fc3384ddb83c20a3a6ecc87706be1f1c5b7c0eb16dd375e40c88e30cad3756046809104ad374e09a85de9ba30b24169824e9abf0d7c6978d5f01f5373e3168a8c9a3f0e8468f4dcd97860cca6e5c64d1b930a0c36e4dc781ea27ea6e2c19b0901370e009800f0079370602082549b7318f437c8db89b7f18fc38286749b7b01042774dbb8c7a36e635186709b3f07e43158c590e52367a6dbc1f91b6b2bc46614db383f219726d5c417082a2bdc29c85e31b56161a588c7b916221ed26d8cc89150136be4918a589b5b156c4724dab816a26926d4c72d0d2d369e39287c49b4b0e141f1c30f07c520ae5fe882a9b4717bc0758baa9b4315e43f44d9f8cb22afc29588029b3b1bdc02d89049b3709cc0ec4d99887a1f1a6cbc5af1b2b1df43ce4d9393d626cc56b4d9183f231be5da8bb90cb231bc19a4d8f8e3a2b1a6c6c6391b1715dc4594d89845208945604d878b6215fa6c2c6730cde0aec10b43e387c6360e0fa83309b0315e42bb813b158135fe21c8d569afb08ec6bdc01903b62c326bcc6af0ce135de1d087a49aeb158426d4d738c7a1a943bd86969ae312cc2504d6f9ab21e226b6c43d08762b5a6b5c3850f111fae3f588229ad31aa43cf4d67827a2b3a6b0c5bd1ac13596410880493cb2794009800f002202226b1c30f116535861d087a09abb357409f47078f6a1ee420b87069abf20944084d5d90662afa6adcd5b07160e0450a4d5b94320e145174d5986f20dbc50a494387b6250a6abc31506b9355613f86de9aa726c424f85a89aa310ac1f0845a9a9f0a346794b85970a1e626a6c0df08220d2a68cc0f50b35340e1bd837913f533661c7804104ad31365ee8067096a19d260fc2e305ce07aa60dc2390d41270663f8a52937b0a3469c86dc937334e436d49b58dc624f414749b1807e00ec2d449ad834a04224d4c6331899266663f8998934b06840ac49a1912a2676373865493332fa452149958c5a19524c8c64d06421de24c6c7450e9e1b6a4c3c64b0ef126060d2810a92fb191c34b409586960d44190821880930254024497586e20dcc4fd497181ea28224b6c2ab0db9254600a832312a125a65e887ac92c3018c0ac495d807e00f435049598cea24d60ee893492ab07e458d495181ae25361a6834b057208624a4c5130a1612e42bf4943861e0df40fc83309283144c250493d8db60ac43714935855a085a497cab70c7e12d428a86da925b07dc58a49258faa348248ec6471835246e3eb8c1e803725a400d491992ca249248bc95d123924564c0891a922325f448c490992f2245a480c961122923864aa891091bb253448448db92ea2402468c97111c123364a888dc911b256446d408992da234201cc9491199009e0138038805f250c017401d803a2232024c0270091011e0138046808b02340224043811a010a022c0310089010e01880428027004c044401180220222007c00f0111006e4d4801a924b269400d491d933a006a48dc9c1003524664de801a922f26e400d49159342006a488c995003524264c6801a920326d400d48e19362006a46ec9910035236e4cc801a91a326b400d48cd930e006a03fc07f003501f603e801a807f00fc00d403d807a006a01cc039003500be017801a911b250400d40818102006a01dc03b0035016e446805a80ef237403b400d91ba0032458c8dd1161232e46e88da900f242440347ef92121fba3f5c9090fd51fa648e87e8908f24744234825923a2092410c91d1041231e4978900917b24bc46848af925e22ba42ec92f10b921164978844903f24bc40f484b925a212a40dc925103522ce49a8cd883b324d40ec40b1926a02c244cc9351199220e49a8882903324f440c454f927a153a24ac93d0929204e49e8812901724f44054897927a232a443c897110d20be44b882e90832384463477192361dc241fc9190ee1206e48a8770903324443b84815922e1dc22bdc8bd0af5153e459854e892b226424a41d990820762409c83f03b102c640d80b0901720640584077902a01da403c81300ed016e405805a900b201402d47ef900e016a006c7ef00191fae3f5800c8fd31fa40064b0b8c9a2c2a589c02d1625237e31588de9837) (q (ReplayFast.packedGroup 6 0x32c45284fb1802e038a7d7c28d0dc13b4e1a6834902fa3b4a7d6c31f06923eae203840900cd3ea61908643069a0d24338867302fa14e4769c2bd00cd392658b8b2d1c9216542cd87270ed615cc2ba8ed29c932c5c5968e489f4f190c33a4fa58b5e15fa6d0c5771b413e8e0b9815a9f431ccc30285649abb17642e8818b02ca35727cfc7b90f6a10345d94f9d8b0e19b41a74f9b8d563e6611b869898d31bc46344edd8efa3b727cbc7d5060e1da27cac7c517463d0c1648abe9f270c8c32287750642257418f89b5093a1a5c35086ab04753e4601280230cb93e3e02d89050de93e363288eaa9f17035c06f815a9d9f3b3c2ef4f89938a0044009800f11b9331e1868cc69f0f0c341b4835c9c8325941ae835f045603d4506496595163904524441992ca1062747c9651d1d1c564b287148e0725943814b1192ca2c426e1c9651b8536ae4b28daa989b259462649bd92ca26f26a7c9651a9d01fe4b2807e937325944dc407d92ca01f201dc965007502064b28080807b259401e49b192ca26c201fc965007d25764b2895c9aa725946a94bdd92ca2f72679c96519e534e64b28d3899c725946714bb392ca2eca614c96518511c5e4b28716882b259420a4afb92ca2bea587c965161d019e4b2806695b3259456c4f858afe3e0e29c84b89f031c2c4c44f7f8972161a77dcefb0f093df629885148f9310cc3e44f7b985e22427bcc17702b13dde156828e97b71f5c5ed4f758be21f0a7b9c17909012d861b7830d16c13dc61a5834f073208627b7c77f0d411c1e4b287069edb071c3114f6b8c8a1cb434d4f698452374434141898312045a383c7d70e0d3d9e0f9831106693d9607a81169ec71ad43d24f618d6a2c725e8cbd116353d7e32287391dd514fe020853f1b793d7637983f30f593d6e3a086229eb30fb40fd83389eaf15c42f88c329eab17a43d74f538bee1f1a7a8c3f9018a0ce27a3c5711e8d3d3e252862f0cb13d36176845a9e9715b43af424d849a15a27a4c7ff00853d1e2f885969e8b17742b186da9e87061c0c487c69e831eb479fcb83111d3cf60de861e9e770b443e242c585a20b1279cc1d503960cc2162c2c508b53cde45385989e6b13bc29fc4eb0a7e15a2799c7d91789360e1f68d829e630fb41988f2f853e116a796c5b10b093cae2a486809e530ba42254f2787e2116a567c1f5159d3c963c48ba708b93c8e2fc84c70b29312e1b4842b18953c8635687a29e3f1f1c5d188169e3b1ad41d24f1b8b72161278cc11911da0d8278bc72310193c563e185470bb13c4e3ea87b69e2311041af81910f8d3c3e3788db31e1b14a43d54f0b814204fa784c5bb0b013c1e22080f106bd1ff63c487fd0b310ff61fe87ef1115331e3158cc69d1b16fc7464f05891613f2781c87f06c13c0607c85969dff1fbc44583fa9dfb12ec2d54efb9032247a77cc413069d3bde1ff83ce9deb117c0b4845a9de708dc17d82ea9de30f9c56a4eef985a1eb2776c43f1a5e1f12775c28b0db93ba62f78998994b32943e24ee7838a120a772c1c509091f860fc87e09dc7068c0944ee1860e09b276fc5ef18fd3b762d98cb69db71a5c76cc69d0e6a08ea76bc62f0c622b4a76ac5b30f3939a6734811892d325a4199412f825e06ec0854cc5899620fc4208cba92cb33144b24ed38d0e03cc6c44ed1903224c2767c55b0bc53b362d68582991307ec64447038e0a1c0c0334ecb845618d41b080f70fd13b2606e834a9d8f018c03087189d8b166464fcc9f0d0d2dee5bd84ec9d8708ac07a84cb008232ec46288c9172a20bc43f8255023611541b1441b899a133c56044198832106c0334ec1829e178a75fc9370f593af645988769d771c6c3b04eb98eea0f441eb82af084d3ade1e882af07ad0b2e16581d304e93ad65d083d505c234ca759c2130ce13ac61f8837d03f23aba657c433061a32bc5624eaf91ce21b4756c6571d571db419849498b0638544a485e28337066c0e34da98c8a36a2754c3f71d4f1bcc3d64ea58c620c444594ea3806e200c74b4ea18b5a15fa74fc0f115cd3a761c98bee9d3706740824e998c8e19244844e978a92064c55f4e9586be0b441b044c38ae6130c2cc4e9381860c4c1994e918cd219ac29d49b58eee26d2747c011002600ea746c1c502653a2e2fa8bd89d130e146db4e878e5a1a62607c56d181d3a162d4855f17cd3a0e25a8c829d0313ac4cf4e7f8126023427789d69cfb17d43e14db18dca1bec6d84e7b8be22a2273cc81917ad39de2b786269ceb02cc0144e73860a1d92738c1cd053209da0e8c1d103fd39be0b28df29cdb1f746b04e63910a398a735c11b1cd320bc4644e6783a6093a732c5bb1505398e1d986bf0f893986443893a9cbf0ccc72ec0c10b05396e24b84b8905720ac6de4e598706281240bc8170bf92cae3bd8b2a9caf1c743e24e55893a156426d47018e021ed2729c5b90f412e3e2da862092f307e412947158e2a2e3a48dcdd503f2279a016c1c50b761882015c02b12f21c5a015c91b0c7e1c04015802d0ce939466f088b29c9f025c04d86269c9b00dc0198598808b1ffc0224b2984ae094c16282f492372ca420b891a9c97250c5494e498d021dac2ca4e478ef61aa43d14e45854e1eb2721c6ef0f5939061158d569c7f18dc11286829c7b15fc71dc4991c7314c425c4dc98ee6372271bc3d919e1) (ReplayFast.packedGroup 6 0x10625c9c9430c562e4a844c3e1085e2e5c4f4845d08b6179c2f48fdb10063e52843c92117060f9c1878dfb18f542162f48ad6a1070a2400850818c661eca83fc7590c4141f6201840100cd1c561868912881b1ee43da840d0e2941ee27a8ad698d70d24635834ea0f31f4c7cf4aff8c5a1e643738afe9aeb1a646ba869ca0ef1f145d188ac9fb70aa47ed4f2f854a3cba83ac371062e088c03c507385020f3a769c72f0e62003a02ec05d1da53eb602e8fac9f3f01747cf4fa980ba3ea2383c05d0e0d106602e84188e2b017438a402b80ba00aa381c05d0e052c4602e8b109b5701746d54c4d80ba31324dec05d1379353e02e8d4e937301744dc401180ba0042007c05d001d004e02e801297bb01745ee4cf380ba33ca69cc05d1a71332602e8cc8976701745d94c2980ba30a238bc05d0e2d105602e8414962701745894afb80ba2bea587c05d161d011e02e804695fb017457e406780ba019a56cc05d15b141c61548efea0df07ec58a82a9066141b602e8dc3001e004c008803f0d3504de402813710213f563168fd4a0d70ae410e506980ba011c131506786fe3a4a832c6410c8624426f7c05d002637ba831c7e510060c446c150618a72161a82fc05d04263acc33985391da526b62d089aca0bb2c5c3848c5720b71db41b04fab80ba3eaa79fcf3f13d1416606c83930129207e40f883a9eb71cfc7ad4df180ba004c6f84f698b4e333e05981049267069c4994bbf999e2cf2228c36b045618ac0fc865911c623ac58b870910b621cc4f0868706ba0d847b4824f06620cd42a5818f054211440b6880d177d415e37086db05c60a3a82ac05d0022003c009888ca0a71b6c36f864d20a30b841474f218ef63c827b1c39f0fb63d8a827c559093a1452826c0190a1e0a42825c05d0a16019c0a485dea0931dec3568698a08f0c9c19288e0a043067481047558c421d5430f4fa189b215b47d050458d461a62821c62d0f321b9c66087250cae31a40b882a50fde200c4698abf0bee17aa820c14f07a940fe3ef8fb4a07b07143124f0b8bae17440c68f0aa07718b43d9503980ba1d7c2b784150f7d040e081807c991710e418a8c8aa06f10e418a836481fb03f403e5035837a1882819c05d0c2e070c69c8764815b02b409f50318b66168a817c71d147940b615c83cea057075c13b50298bf61f1c0c7859ca04f225c3e387c30ba20b542a388ac933b18b44ce48df89961b9c46f5025862a28b262fc36918bd3b4676887aaa04729340fc8a16a04302e40ac4e8f80ba003c747501f8c56195280ec17d084d406e02e80110026003c48a501985ce370e02e8dc28feb0dcc3fa49a18d722682644c6eb1911354e3b98d528d3f01740ba80668d371a7c34d4ec386e23b0a20dc0370835362601a8d88995f0da46574fc5870a1f826c9c9731b25360e1be8d829d071c347414f9b8e6a3e6a74bc0371d2d306e3248c1a9f5f19347d74d718c8235c26edc2df1bb526162ac89848cc7198c7e24f7783ba3dda74dc0b91d353a663228e98a02f0174008800f0026236a80ac05d0022003c0098916a02701740078013002225725e3c05d178d370e0088dc298e30da463850118f7a0f645b0500f864a1de2806c1ed16c1402e020838904ad402600a8028a00f1abc592500587ce25a2801c5ef173940061cb834c9fff0f9c3d64ffd87220d227fdc4331f0d3fe615282a1049d078e0f1823a9fef3c0c47b4ff58fb635da7f9c1dd0431102e20587bc9fe30a3436e4fef87e23ac475f4ead976a2ee47564fed88ba118416382f29fd70c341b04fe98c62072c32b4fe78e521f1416889e09d4f0fa47534fe5976a19525bbcb7706c1243e186890e9f6f12e4727c0170051391e2de8e4699eb0a8c154846093f30a8417949f5886e1f1a4f0c62b0d052776373862d0f32195c4ecc3d903da0d224eac1db043127161c58786930b127425d49478df61ed202ec05d13b1026e2f78922813305ac22e408b87e20c34199405d81362fc44ee805d13c216b47db405d80ba1f644fa89dd013626140458fb70b7627141c68789123e1c24596843319da03d45d1809906c60b4c55f409b80ba1f7c4ea4099930a251c07a837b09860d7c18b83190fc9025e2658cf480bb277402e89f90136026404b8e4f0c4616e42f789f51fca27543c2892117061f0c3e3871b08521d942408cfb8dca33ea7f2c09b012e2fac3114fe3831e165a7f0c37506c539262658e49114537a62a68de896672cb45994fdf841a0d3a7eec435179127a61f087ac93a3038c1a749cd87e6116a02ec7d300b91fd62198ade8fcf144c2ee405d9c9e1f9c4fa805d06f61fd202ec05d0e161ed202ec09b012e188c3dc85ef00ba273420989d080bb1f9c4fa89e90f720f643da86e51c9e1e2c4908bb517723ab437d805c8fcf1f9c72749d18816275449189d0893f127c25d4fdb8546116a7ecc78515e619627ebc15707a93f5637386569fa72d0c3c440e9824e03a27e8c5e70f5534de5dc8b8307f234dc19c4fcf8c221d927e6c5d10d7a1f0a7e5cf3f08b93f260ab85e29f8f126c25c4fc589363e0a7e1c8b31f8321dc56f4fbf9a2a08ea05dc0bb0ef12fe65fc84da8d3f1dcc34f4fbd908224a43c24fbb826204cc059810a9f6f3edc7274fb98cb21db419a4fb78fbe275404d809717d6187a7dac3070ec138e655b8e389f67)))) (q (q (ReplayFast.packedGroup 6 0x27228f2cdcb00f9478e5f1834ea04b0c3481251e183422f8a8ecd1d9232a17bc6148998a22324845da89a12221477e39a82ff228104ce4e0813323be16ec68151df8266340c49f8d5882671f1c3c3895112422ed409951dd98160baa8ecd195094617bc4e0878512421f1c5da813312a310e452a413388724762097c13312a204ba8edc58f11654766526899d14a1475e52a8aa91b1e2ab28e4d1c91499475652a842f14cd474e528842f14c547460fc8a40a39f0bfc3b251cd801e0562707ca55155e28ac53383790856383a8e5c1f9221547262158a5ea38f0e541a551c58c0215928d7c31f235d470e35784b8a383180400951bf8d1e1de28dec77f0b4546ee1b78a38a3730a1437051b78d6212e28dac77f0ef20c9c19289b09b9f373c54451b3954a441c51351b19d3616928d7c325043546b65488a41121e284a8a7c31f229d46ae0d18e8ea353069c22651a794a631ec51f51a5972e29628d1c37916cd467e8cf8a80a34340bc563519f9cae29fa89ec0852279467652480f513fd466e542919987c229628cbc3e707c228ba707ca5515522abc7078a2aa26742741a550b985d242e2887c7db1ce538e6312846d0f410efe21491331c72443c32f866b16d242642ef8285077e1b748c7c749057d46368c085dca29f3eac1a7510fa006465271cce39221e453c899865f2006450c21485df1a86056403090511949350e6a1800ea0a746048c784b69c734634899914f232a414c00b800f0ac638e2829d10f2266453c71d85e302b2018c0308fc720ad38e671c90530971465671d85dca31b44cc1748e392319464e1bd8a0aa32331fc526505380ca414a8c7c06520ad46361748d5520a5462e57091730bb946265f190e498db42741918c6ca2f329cc5138aa5151a45e450751879cae293c18783e71cc63ffa8c2c6bf0765460e5568aa9196228aa7d9ca4f1f66285a8c0c531093212da8bfd0210bc125964b28a1ea2fb42741a7517b94a628fc18783b49b5f36bc52351798996386a4a5c003129545de893878712422ea444187c522da40bc8ba8957132e273c7058a54a2eb0c3c1ed83b496632cc44ab516d94c6395c53040bd8ef2177c2ee80bd22e544ce8b6910f21ca055c899917391ca12640405023a04628b2817d02f147545b68a7916d089945c65568aa922df1c743e5516da00645b27e7c60f1f9d45b604388e50bb945ae24b84daa2d32ab48b3c71d155145961cb834aa2c72ac41b48a64a2c321e43cb515f9ef21ef25f1c0b5227d221e5f188870ee145763d0846d0c4d258607084bf002e25828adc535097d454e29a8764a293018c0328422a21f443c8a780112292454a8acca5f07e228e28abc209057d45563b285350971454e88788e5226545465538a531b1e2aaa8a7c1a7229b067c2ef514b8386019a8a4c64d2285451e14381eaa28b424c3c3514385d20b8436e51418fbe1d9289fc17502b1443e042910f227b021c226513b861e2f8a89cc6330d0544de540863314fd44d620a87bca21f021c1928ecf0796443c321866b0d621a8c88a5133a0061772898c8e711e244bc895c895225544be54f8a89153a29bc896c4cb168d44ae32c89a1147a07e4513510fa006443a894c3931d91449e5558e57154d449689187c4803f007c5555123953e1c7454e51219ab61e3288fcaab19022a9a88ec6b32229443e00c910f0bb9114655189bf13ee2aa45158a41061a114288dc6491609446654f8c811539225644a8a9f0c662a7288bca9f153a32c45115115847e07aa889caad22233204554510f8a0612e2886c6010bb9442e3168fd88d271a4c3bc5109861a0d72883c30d16cd441629a84b6a2071dfc2d451018a4a37ca87fc14f02fa0f5287ecae706b943ee142877300c64106033850b1371067618f86dd0dfa34e4085cfab208102e60ce80b9021543e628b85dca1ef2b1c52a50f580c6019421250f383f20df4129503d8fbe40f27e9cfd313c143c619383d6a1df084c1c88350a1db18f42d485a70abe127a875c19102351c8611487210d0539de3ef8e76a1d314d431350e7860e1aac13550e59d9e23942f150e38b0e0304578caf10665438676785e311ca161a86fc7650ebe0b5c15586b1061143763b989b91a7238e2850c067213a428286dc6b120bd43663bc8321064600fa86bc777069942f631e82352179435631e86970d421a9c11d50d38b6224fa868c20f06a1433e0808e8ea19b037479650cb8c7a1a9c34c4d678272359a864c2e50475431e1f38fff1cc339841da50c590ce3fb2861c4d7007d43061f8845ca17f406434e50bd8d4e1a7285dc4d70d4142e616d8764a16f3cbc1788256a16b1d9c3af82b7061142ce4238804a163144c82b50af89ae1364007803ea15b004c007801100351a3683690130d1a16aa6e9cdd3076942ae03384b50afd42a6324864700752ebe1c780410f1a2ebc08c50a7871e01045b650a58aa6136a851c5bb0b05412e301904a98130e746044f178e4a3c5a7cbc6ab1f2d428606c834aa13f1d6c3a782bea13b10442078066a137334c7d2817d0a72019a84cc5df0bba053c2858066a12f10cc33d87c49c170fc444889371e4e11745628c2b05463e540b58e0aa12b1df42d785a2a1270dec1ba8a00a123283c1c68a628337189c0cd861ca11f32045464e079c0e0eca846c2050691422e3dc87b50e22) (q (ReplayFast.packedGroup 6 0x29cc5528977141e289c7249178824f297c21991248037049c00d85b90b06037c1df923f017a184471d84b9232a386403285350c021e4c35a87d90432332c0cd4793863e004414383cf07fe1f640cd4611863e197c33584b50ef21e4c7d6440b863e0ffc89441e5878a302c36f401b824e006c05e857d24c2465425c853500ca38ec70c840b063e0efc251923f03ca1aac4e48611043225341a783ff0759184630085ef0c92004430891df050e07b41e783d9221649a65f48a64a217340c3e392671546442c556526795aa4996219926394be1b9c53141e5877e049c05e801b0afa498418f85ad247e38ec7e491950c0217bc70c86b70f021de4915801103ca07a417e91dca45717bc91552618cd6496e25a914e933b26745148aaf14ea2a845478aab1422010431686e701ea195408c882f11d526763c28921176a26745158a9114ee497c509499d9d3a26748dfca0b14de288c92f8a889d3b29cc5468a0f24be289a46ecbe914c5006e093858301ae037c060893f017a0efc74e925b0d5638ec25c91951c3248c429a91bf1222240446e88cd0036497e07a8baea37f18048df80110eb60bfc0cd525b8b063a7406b893f1c761adc02391951c3248c42f7860122e648ae488890111ba236c00d80f519dd45ce18f820500220a1c11982fd079e0d0c1314e9d81ae037c18f84b51f56019c1e78285050224248c585ef0f861c7435188da824f0384351812699c71b841e285e1084317bc5b841279d3a038433580bd077e10847e4831f024e1e6c2df8ce2824f0efc05e842124623f2474e80e1096e018c33589d10cbe4414358925b024e2d0e488890111b6006c5a18908824f0c7c91885c1024e48ac3089172824f0d3c0938348a4bb2abc5548a91155a29dc5a1c7850c662d0a308c6010c2249628b9d231063e17841e29172a49f021c11f517383d608848b98785124e247c5748709249e298c5398aa5144e2a341c5807909961db462b525b9f923ebc48c4e9d9d3a03828dfc31f0c92004411c8287237e0baa122c245134149660089147183e0b643b252579516296c6278a8ca4ab29fc52c8c4f150148ae0aa922a9d3b1abc74e866b1b75494e5f58916a28f451c0084e9d817a0efc210866b096e018c29a80650d62197c74e8fc913a22a048b9924f8f0a249c53f8a1d248f2ba4658517394ca10cc8934e9da082263438d8b890c39274618f83ff1d3a2742210c31f0a6210847d5866b079e2e848a781570d3e0a141409172a3cf479c2c140bd817a493c2dc8583248e494671d91e6a49f491c07047c9958e1f24521524d8f9e1ed2925cabb142949268f390e511ca02145f152478d5e02f28bfd17f0b4d49162df8cb6a4672a745128a61128628ea909c34f06920e6c0714c6d98da45f4190891099bf08ac66f52038f5e465c5168c2b148547668cb9213145902f64c480bca31309bc65250539b121a1a05ed1d920a6480c35186b1017a128c8c49151246648fc6b78921124e2ea45c18ae91f66460c91c8aa51476490e21c9186a473363c8a452339a061e14493891f17fa2ba438491791f66363c5458a0d22ef03d465540bda46602f28a4ca5123da289a05ed05323b21a8c35884b70a6a460490180bd24722a0c6b7892715d23ecc6ac8ee90872178409a9176817b414c8ec84b70a6a480c91c84b7230219ac32f9149017949063ae848296871c745a187eca47f16ec49f523d82d6118291cc7df164617bc300923905fe48ee6059140a47300440078918a46f17bc91ac7c30f8e474c38e920896771e1459d8dbca31346247665233a30248c62ff85dca45f293c7ff8a3aa3c72b1c8f887c4817b26642f785e1017a478a7fed09d1ff902f63ba8321017948b6060834ea43b252c90e522b8c061782904ca4f085e2982901d053010a239470c51e998fe291a829d1d90cd6197c1df86a30d62414c25a8f452456480c91686dd23d648242ef87df23d148b63988ed30022405c82a8df123da2442901d22b23b2197c829866b240548ae8ec9053096a48a28f4d1e91ce60abc1828617090147a614791e905fe3f3c2c152039e8a48ac36e91eb2412177c86f85832406405404d9054a1bf184430790dea4134824626827f239948ae38d8731202a1a1482a50dfa1be1b72914c6030bbe47940ca87450e8e188a829d1d90cbe460425b90530db61b844c685350e5e420c30185e1032a188a913c067244b036c8514f458a223d1217bc27f05ee0afa8f6c31506f247b2911c2b50849488660586dca43f0dbc578521d9c1a37ca90dd0a3075948665638a52a21b14448865217808e0ea4131521595161fec50642cd87720ed41668276a4270fc45215211965e254a907cae918ad48362658c56a417292452d842b12c93dce0be8f72a41301840a6807f051d306e85981fc92bb404c60d895c991b0c5464640b3816600ea903c42b14b148161d6894ca407480428591eb0dba09fc8f452018db60b8c37051ff958e29328fecc7f149d47ee1b78332a3f3080c0f551f782a601f28fac20f069147ce157834ea3e310cc52151ef87ce0ee28f6c43916cd47ae32690830db947668ec91eb236e018c032853101c246542f191e71c32269400a8ed30dbe0a3c2c182fd1f9d47960a4815323ca019a8f5c9c923b12bce5798b3ca3d3019c14780d500fd479e2ee91e10bc5272671d86b70e5a) (ReplayFast.packedGroup 6 0x2f42f180171ef226940b982931632018c25f92370d5617bc0994b198fbe180424082ff00250a4e00c80170932178c4d28061052605cc70c8f790d46180400992370d621a8c17f84810e8a2c620f2d07903c926762198a2e8eb728cc349c1f914390f163e187c70e3a3922122c0f51fd507a67d583ce83cb006c24c849b017a38642f183bf03ca07a4122875b0e8a12642f183c50786386424d86010d26004a122c1e90d561a8c3ad814f0bde006400b83bf0946091418f83cf133a01942578219069227441b38b6919c641062198a6499c71e1c4908bb5194a23744ca86e7150932965f48a5e933b0c7c2518067097e0ab413e83490026453c1b38609018203744ce4245848a12bc2f787df16b72fa452c42458032086c0338b5b057d07a60a785ef077e128c0f483d9078a338c6528fab095e2a0453e8245222532962518d09194a41f2684c5ef0c21338e3ad874500321ac43008013163308f417541e9877e2c6418f83cf04de07a444a84a319c62abc5558aa715422684373871d11c623e43634ce3863e0f3c0f485ef0946338c2578a8114fa44443c24ce380ce2d6e13e91c0963307a43ad8745077e128c58c860100262d6c0338ca5895e17bc3ef8a81194a1f0c817871d15520fc45304ca58f86448c122916696b709f48bc82be963307a435b442183f228a20f4c66b09621804033801304fa427a0f2c01b0932126c05e85e3029e38642f783bf03ca07a43558b5b063e10841ec83ff24d22c6460fc37506f2286258cc7c724ce2fa4533442189360f3c58c82d708412c6600c8b1905212d6e0f486ab003612642f18e19093602f40f2814f077e2d6c30080130e6a307c0328535239e109a60fc1e90036126470c85e3029e126c05e81e50d560efc5ad860100261cd41e283c300ce0ad4349c69305d52d6e00c821b0936125c5ad80670a6a307c39a876505ae0b641e787750d41307e00c8013052208ec1e7877524c12d6e24d8b1905f2108415f4b1980262bd415583cf0eea078c9304af58aaa158c3b241e9803612642f18e1903ca17bc30080130036126424d80bd0bc6053c1df86b705fa07a421083cf0c2248ec29a907c8c231f1c3e18e490bb71c7446e442184fa0b8c8a9806683d31adc17e83c3079a07a415f80670a6a311a0f4c25923b907960a7866b0d4612c40338601002609f417c82bf078649e407040bd9c323d1490080128037079405e842103d2006c2ee85df231649dc57a88e5078a446c15c8087232a197c88e401b83ca493400d44519c921f1a070c65f0ef1006e21080bd003607940f483d90bb636b42f183c50786053c70c8fc90bde0ebc25186af0d6a1aa48e180e100ca14d4213821f0fb62c640438609222a1dcc6b08451226224dc3d687c322461b9c3088a8c96331f6c92c87731ac200a446fc5b90b05176e6d685ef0bb507a621081e5017a006c1df87bd03d2462c93b832520e507a66d68e190bde0ebc25186af0d6a1aa407085db064a0f3c14381e900221de430484510f22160c06088df144a28ec54e912b03f223ac186836b16b5237e58c8a39146228f451a902f11bd2c6658c8c81144d2c6644a87c322461c740fc8a73151a132c58c45db8d5249c2210c1e50842177429891c288430efc05e85db08412bce1e686e08843079435780bd1c763f2446886b5119a1aa446d84a3003623840fc8b3d11d6216c040807f232a17bc70c87c30e3649bc115836b0fb6093c176915483cb02f49278af30bde307c21091b70a6207942f145db9f5e176c3c94c1f95e617bc92780bd077e1b5c21091b700c6019429885351f922dc43bb83cf0daa2fa448b830722812dc660590408daf0c94684442188421adc335865f15e6493c21080bd077e1b5c5b88325051a34540f54b718bde2dc429885db23020f441e98327050a019c2ff922524551b5e32f8af3249e02f41df8ce30a6246042f786d70782488236bcce30bb60f5c14286d700ce100c0be90df0b051e4e192879295e7177429891b7194a006c92780bd21320a142ef81550bba144421083bf09462bcc1e78b79235e463a579cae115ea100415c8af30c9a353c60f801095e7244447088d111b6233489081f915e5329605e924f21320a1432f86dd0cd6463c92780bd0bba14442ef815521320a1432f86dd203219ac5708af508020a0448b865f08663292927c0bd20f2493a93ec23305d549ce512871d144d493e05e927d1b5a38649398325077e493c1e7927f850e1804008524fa49e46dc29a8065003602f493e8dad0bc6053c2f78427060e48ea927d24f08421ada93ed24f232944ae554912b153949ee5558aaf048a2a82927c4210cbe19ac93986b1017a0c943bc924f1b5a48c43c0524f864a177493b88e5249e0a0293cc5ff0f0149de2ee85df0a62053c03352758866298a939c421017a462c2f78dad24e33f2446d8c811211451e0aa83d68843451c35186451c7610848ca526f8bde472e5f49014a28f1a8c05e91951c76386400d86ab1f92472c25c8065043e0c943009146a4db2aac54f8a3d144e07e45b0526b86d6010407a8b76a397128c8e552618abe158c35051d1864a451e324914704720042140c28103d5472e48888e111a223348e58908a2f309641755125a3a228aa591c7df1645442e42b89c89c9310cc53049c994e2313c52b4793851a0f5a308c9ef136e))) (q (ReplayFast.packedGroup 6 0x247c5d48b8311062ba43848fb32216449c4f589b314e22a9418a837908723c44563835d1c0a3c5c11188430402452473187aca2932a9448f8ac7136627ac18a910b06f21c247888f1710c61c944908883170610e47028927172a0f8417a8cd9141a48fc53f512799624522333c6670035442e5128d8f144d3b3e0df86b123ae45446b78921124e2ea45c18ae91f663b3c51e8a3b19622852767d23924862a92334c3d50da6178a1e2c5330bb9079647d86c4837f079433486f90d621c3c3868bdd0e9e1d4c0a783c520fa493c0df831f229e2b24330893301be10a422180110c12442c89341bfa0fa053c0df81a70886178c76780130a2d06fe23e8481037e0eaa1e2c14f249e0f1418f8fab0cc224cc93f83d4878b17bc91083c52081493e0a785de9f93145c7e4523b894201fa91bc30d1462483450a522b85fe0baa907c8791f0d46ce53b84cb15210f166ad83c524ea46ca8eec22b19620c34575807883cb41e40f24fd7864e3f5a8d9d1b31479473e1429098a287177c2ee814f0a0e019a850c5070bb932f627885dc981b100468a828096e3187423c861e83cb32f40f2863f0d62006c6068675042a17bc31f8b6908522dc40a7840917413bf61c990a0981b18fc4ac8c0d0db932f60f2863f1dd63d14358801b197a37bc0aa8efd0cea085482585e49dfb18fc7a28eeb1bde19d40aa893515a2426415c820b07aa0c9c4884def801e37ba65ec1e50c7e006c65e8675042a426265ec1e50c7e3bac7a286b100363bf431f87850cea249c574893515a21b74370871b0f8a10a449a91cf202e004400790ad119a24042658cbc9dd71cc47754d1ba286346a77ec6b100363bf281ec5b520793bf631f8f450cea24d436e871b0e6230fc2ef8155126a3bf40088775205b40b410b4efd80263a3c77e51cf82aa473c825512b88860efa885c5ef221629fa0f2d12b03ca17bc358911f003617bc8e1910b144a29c4545857f0b0e16ec060925f1419442e3c28927123e2ba459687c30f8e2f6438e89ef12ee29cc5468a271c56132c677910b1865470e8e18a7e9c870fdc72151c38f86454e38e8a80a25717fc0f2510b831e1dac2ba9052a0cb08548a74ca1901a218c17a41e583ca006c2ef8ae10bba15fc2c385bb0b5a385465090650cea0854106869f0a0e2442650c31f0d6232827bcc7290d0132863c08d030ef21e343208643124e236c48492471199204e38e8ca08d9707bc1888225102519865d083d505c20a420f2cae10d6207943308b230ade177c0a78067225608544e8466183ca2b84358801b2462177c0a7815516861b2c18f91dd0cc22742365d231130a177c3658e9b0b551b2e3b987750cea1b2c5414b438b6a07144d246cb8bbe05540a792310fbe35646b7892715d2460c365842908861f1438d902f23661c7480b856d0a06232e73980668d9735bc4938ae9124223ec5c1893503da177c0aa923109e2162c1d785c3079e0f6415c907d0f5a085c297850303b6188c00881c508ee0bac38d87c50f86064c3658b6114751b2e3658a2704563de2365c63313522d1c36586ef0a920b2c2fe88cb10c1079657086b1003607945a1910b063e454c8328778a2a71ac48a98a7f1cae29cc5468a2714c6132c1c5878b16ce249c3b6920ea2a71de432086430866245a885ca832242356c5d491c3124e2ba43088e490f8246bc8a9910b14e6298c84b87ec96872b843b987750cea17742ef814f2456085410680670a0e2d0a915c93523ce0f3c2149221a24e356c3c38ba9238745b43e2902f2386395c4f589b312e6382c55451c393de26dc4bb8e0b1559079657086b1003648c42ef8985029e05540f2831f23ba16ac8e18778a3bb1dcc33a81ed042a083403385030a0e01fc488911311b6240446685b50456429c7c441e58bbe05540a79231130a2b84358801b03ca1dcc3ba8675126a479c8ee83cea20f2aa45158aaf14ce29041c59106a3cf0ae4213512b8fbe44ac2148443088a449c6ac87c50e3640bc73991b30ada395c80b51dd8852467a8e7c2b907a5470e3208643007547065538b47155546de00981550bc9329e8de85b5194d1e4653283f1147d1e3e3c8878f0c4146be50f8a8b151a08ac89c518f8f8a45e621c8a46a2cf3eac18f9212a0631df4818515f802224628aac22b1439454e89c8689099629ca898c56d238944ae3ef830520fa120423e81c5075544765128e491c81445631587eca22700fc01d85a4a2230c1483e82bea1bf1abc25f509fa0fa0f4a099ca3f155e294c1f3927a8037006c24c81330bb941fe2dc89a4a0e7180430180129a0f0c7c3bc4c47988e265451e4c47932a36cc513496184fa019a1dfc2ff090104ce00d8133077e126430186af188e25842f14c478b72479a58cc9ef1be50f0e50f8cb115150efe00d86030c02004c09984990bc6053c1df849b24021aa42f783c30c2e2c6492a87d905fe311a58cc7d9095e019c17c8c46878712642f1814f0d52180c30080130fb21abc2f7849b1a0e456c31387910ef20f0c58c86108bb7176c3e14d078fb21aa435a80190b7212bc3138067047a1d743a38d0683cb16ac0f285a2826704cc00d84990bb93de65398a27214e283a671ca2314de36f450549a5a0fe187a0f2c5b5020904ce00d8499002e079409985e31c32457a149c52d0f5904ce25183bf0036079424c8e190936) (q (ReplayFast.packedGroup 6 0x626495824712522eb449089ef136e25dc552927514c6283c7868ba31dea06440c441b782a606fc2e181d713ce26bc54e912314de2a7c3c2892715d226a45a38857036d075e0a98a850f0a29fc54089db12c649a20dbce5705a215240c9881682a7054c69c87510e9e17bc31181730bbd054e12e85ef037e054c0eb81b70bbe177428580670292053413b88d0836f054c00d85ef0e8a06dc54247458bbe17742858c78836f1e1412e8153036e1d1248bcea918851d160eb801b0bde09840339149148e24643268a33061e10e470841b782a609740db928a84ef19347a2825b84b600420ebc0190c9642c20dbc01b0bde09840338a47229217bc3f3801b04c2019c0eb8919036e1d143a3861d0c4607042e041b78c9a3d14190820523d606dc4d285c101b240020ebc15d0fce24844418b830d7248c488685df209604d40bb817304b2245c21789e907c23d7434286f1076e0ed438d82cf03ae09dc8f58861007200744044917922e405412dc73123d509663ef805082a709742f781bf02a6056453e415384ba17bc0df815302b301942ef87e724522f8c7bf4153950a30b412e928b0f0a096c18180610bde170c4908929176a2ee44418bad253605642ef910d026a054c8e68ed304fe1b7431482590fbe291c71b829505ee3b940f686590cae14ac4ed8a330402487212cc41f057e096494e41598bde1f9c18180611a861f7c0ac864d1b963d143a387310c4606f4008415980fa05642ef4d43883e2464101c20305060afa12dc5ef1a86096c3c24d43841e0c0c030806507221f7c84e91111dca0bdc1a88d4301c5096e4938ae90bde1f9c12d89190c9a0a0c1908dcb23f21c6c11087c513c2482212dc20f0606177c88680b502a6003c769827f0dba435c12d929d888e0baa94dca4718f628ca772c39d1dc945365278b9714c144463ef81bd00a123868d28a4684bb17bc12e825f8dfe426212ec1bf04ba17bc12f48db8a163eba12fd29515c2177c88688d102aa453212ec1bf251609742f792950b86177c8868ae12132053c0aa82952522453446d802f003a23844808039122a097c48b838118624a6212fd29106060a1400d82610fbe1004888825f090a07140148f7ea53318ac562838118561bc43c38df3124e026457487c1032610d434087ed0a92205a94bc42907ad4a5632585131e8a3bac8db5279829e1792085c31f0216019a12ec25d14fd2b4672487c484bb17bc945929504ba42642f7828515a220b457089190c9a080c1928dcb03d61c6c1108ab11fa545363268eeb0021097600d826125223eac033825d03860142130c56f24f109768a6825d04c23eb2948c40706064a4294ac5ef0e8a42642f782851b962b44949cae11231453618f92871f564a44033814f07aa0b848a6844aa5230a1410782be8cd30c7c7d586689a9f19341928d4ea51f21b470544cf8e4e133c340528d9bfe017c7ae528b837e1ada8abc28322ad4a268a88066a50f0c7c7d5927aa3cb023c048845ea27f177c3f392390b0e479489f5285801e37c2465cd3911954a0e39882ff088640cc240527b87a20f3c0a7927a9deb1f143948abf101a200c43182f31de90b1e6e887c5058e0b4412749418c962502940c2290e52278293fc52d0ca949ee1428066a4f31bf4285853a813324ac123892117060fd404c87ae9e1b2e0c5da86f11e1a407a938c037006a1a1a937c7d3128d273617889cc959b128c566801a9fe70ab47f9488b8fde222c62187c30f8e1c8c78b8d6d086e0fea782c5451e0949a64908927176a2e0c5748fd5134233043cc8b471fce395c152852902e23a8a4eecbb5170627720e3c19502e6071a6cfc7271b3d499e0fc8fd4a4c323ec65e8b02a4bf15bc033525987160e344fd5243949e1c74528523981ae161a910ca4723db1a1452c47178fae1c5a8ebc6030bbd06fe7c081bea1d703641a84e1192422e0c5d483e71ffe1b948754c878996321c04b4c798d3e161a4acc4c9168d210e1b78a3084030dbc51941bf84021be431f86b1037e199c4ac867503da085410690570a16144c0338843145229d45298911064605340698779017e03ac5538781062a08ac07f8a1100820ddc5bb48438cce256410086f90c7e19d410a81bf041a1ac482b850b00ce144c0f6884318f21e0470891ed192223328c4c3152345384664888da98f307b482b85130a16019c4218c79119a0c5421c8323029a034c3c280bf123e03ac07f87091a060d7a63cc37920ae142c033851303da210c3c3891f0e12384446d8cab064605340698c789c23415c28580670a2607b47088842a2a3037c2c35149829a177a572c0eb1955210e5228a4f142e22344218323029a034c11587870ef202fc4938781172a03fc129804113fd25660df82010df21ac43338ae512b122ee3f888bb229125664ac8a52a1d722148c483b295cb06fc10086f90d62199c5724ecb87ce0c3c1d94e338c6e3b2a6b7cf4321d52d9e1148e3295cb25645728a4e92b318fc4ac8ac695cb40946ac8d6f12422ee4908891f0e12249c574863f132e273c50b8a2d04562d9c1b0843f15ca256638d89590db92b963e186831c7e1a2474b86350fca027c5728334a29313ac27685230ad13b3e0d78ad6840306fc8eb8ecf037e1ac43278200a24f146c033510b915e380a100d15104021e12421c379142d08061948921124e) (ReplayFast.packedGroup 6 0x19a60b58fec8b03320453944fd82b200a48e181bf0b0109de37987e3054a1eb20acc277005227049458277037e056409980290cd21f0c3e3871b085215fc3f3904084ef06fc13b802902b229bc54e89e712de160454484cb19de1e14493891f15d22cb45ec8c331c561dac577868684ef13f401487c704ee05640df928b0f0a16048fe8951124e2ba45fe8921176a04cc3e387c30e361ae43158bd524e2257c5ec8acd1086232c3a28a49099633bc1ad8bcc919731fc51648438afe161c06f8d3900ce44fc1818fce8b0348c471d8ea089fb09dc0ac8029037e4a2c09985810cd204cc27e8aa9148227dc4df897f0f861f1c5ec871b0e5210a42bf85ad0b761f9c3c28a911426299c4908927123e132c6778387086e2ee45fe8b2d0b2a22ec05588111c5604447b387e889fb19a409982430b861f0c3e3871b08520b542bf85ad0b761e144908927123e24ac5c18bb917fa2ba459682470fce210c4f589b312e628ec5458a0d14c23aa41c38c2b158a14b46f984fd1a5a1dbc599484397062ed43e187c705aa18ac5ec8f0d17aa257c4218ea91195257e049808d13be132c27648cba4e2090c2e1836f09fa28043ac8a5a908728d44fe875989963462334c01b1c763b0469c4581836e160213bc029251629dc33482771462291453889d7133e257c35c8bd90eb119a69458159005219a45188a7714e218ac09988430f0e24845da8b831e1a2b3475488ca922341f493d48cb946229dc4eb899f12be090c2e18bd90f861f1c38d8729085215fc2dd8785140624ac1c3824709fa295c3f3c3070fbe41f4240861b0386232a27ec3f109f919a60db81330b034a1c085806707964544334801a82b32a0c01481bf2516056453f8581232229fc54286b917b2268c4ed8963148e28cc3acc7850e8b0c3c1f3892117062ee44418f0d18f63a9c3e38e031ada21740b78165066e07cc166458194fa2a1431582430b861e14490892712562ed45c18f0d15d2091c7f38bd90f8e2f5493889db105a28cc52c8ea907e20e0427ecc2b086e37cc03b816b218905660ac8029251604cc3e3842904c236ba13bca450266248c3e38a570852098618383910fbe427423e415980521f1c2148153a50e04ce37e801b04c100a60df928b0b8600a44dd89f3154e2a8453a8aaf0c56054c55586e70e3a2a0c0ac8a3f04ee294c0998fff0952129449b893911e223fc8e086c50f8a152488584fc84ef2aac1448aa70e3a18ac53a89f3137625ec1d7858111de47044d487c50a920b440c98077101a218413b42899912017c75442778dce0b2c57f86c707f223f462188e718d10566553871d24322a9c38e8aaf14ea17bc2c088ef10ae1f14547842915c205642ef914324ee17742c381551222433434f80470a0645ca0acc31f00ca083c7fe904082a700a455781bf15422a9c31585ef25161d143ac8a3f02a6294c18781590bbe1f9c2ee81350a1614440338149029a37bc488873105fa0a2493e827708521b948634159837e17bc0ac4153947e2abc4f989bb12f617bc84c86ff0606006c94a815307b2100415c830d14ca41048b18e0b22c221b443c881b0b1e0ccc7c38a8f0182088479692168eb31d142f781bf0eb217748ca850b25111d6694585ef0e8a1d640df81598dfe05623acc1b721311d160148a8284071c6c34241b78dfe4a420a9c2851fae080c4884029837e170c0a988950052279c54e912314de2a7c55187851242249c47d8ae913522d1c72b82d10a923a5c262885d115e315421c835305961bbc14d8ad48053054c0df88950b8600a44fb8aa9155a29dc8b487851242249c5da88fb15d226a45a38e5705a2152474b84c510ba22bc62a843905961bac14c8656805306dc0a981bf251600a43c24189880e083c18f8348805322542f78921176a2b340c4875300520f1438c402992422e0c37287ad0e8a160401481d7947a0f9c528418992422ed45668b830b86075c61681890eb21b9c9178921176a1b9c7c88b830f3223ec38e92691cae1b1c1d889ce8eb324845c189ef136e25dc5528a7314a228f47538759060e4a6453141899242454403385810b0e0374495824712422e0c5288ea703120bb41838a6323a64244670845a831348e42f78189040a42844844c2d92422ed456681d711f62e0c5d485c3052a0c0c3a287590dce3f543cc81ed07b20afc13786c7205e1f048c34759954a29cc5288a3d12422e0c63d830f07ce3c344bb89b713de220c5dc8c2d253237cc3ac8a631c1a05941b38387076a283c2148ee68e8b0a54490820f0b0206265398aa5124e2ba4121923f008e161c2bf80c10b5a2a342658bcd0442098c1b383910311075e4908b830bde170c2c08aa514e6075c2ef8ae10bba450c0a781551212019c297850300220bf41198745147a3aa4616c977136e27bc4938ae912422e0c2f7929914c61f7c8a0861d0e3616b43f68a8c8e8b24845c18243040a161c06080dd008e098c1b3839114c63d740c441d79242160418181d7005116065c18bb50bde1b9c9308f910e3a1c8c4f589b3208629c2014c91f0e12249c574892117062a945398a3d12ee26dc4f7830300c20a542f785c325322b8453184010fbe3b940148a0f0b0216b4546911504bb1f0448741d780ca0a5449088fb0bde090c203820f063e453c7d682bf1ffa030406e836704de06243738cbd0d91))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c8358f62a42f0bf490b515f801e004c8af4901801e004c008890099fb0e8c67e4ddf8f9a1ad46ef52178d6a1d828f7c8ff102910b621691748d1b1dfc34650598822416205ec513017945ce3e9908aa1fb0d7c07c80f721f941ae3ef906a9f2b02447ca51638eda48da819d17318c1210e3ef8842994302446504ca789ae329a330c31f0cc130361928c0c8d1b3a3c34646198c3240ca82ec22b20b9416603090589d6b0c7c75a47218c661c8281cc7df20714016187900484c70c0413140bd8c9602f2365c6370d95458618791eea1370af484d50ed8ee643b2015c7d7005526f632689bc9e0b113c934451d8a3a3c12826c32922c5411e043904c9d0718f474147018fae1c027d1c31f208d06560ca8fa29efb12647be511d811e02442304f458df23d1220ec0a10599106653c8a59128628121b2c3650f9e0d941e2c3c50f721ed415e8419242e1072687cd0f14f10d968b083649d773ea4109826d04d20bec120497594a2313c527436586ca2f8c4ba8ebb072a1f746308b750ee61dd488e909d0bba4604299866ea23b0d2c07185dea0ab2b1c5244c638aea318a7d4c20d1f513aee4ba8365150a2f8c75d8a79148e2f8c630902514fe258c4ed89a3146645e45409153140a0f9c487836d10ee2ee444189131d262c6c76585730f96073413885f90bf62b024bac97515093aee9208e2298bf16fc903497586ca317c5f187d924ba49ac5238a59008e49f44ba8ebb10f2482c82a8315223949f610983991f5249de136826905fa090282ac97520aa3aec43c89429d7710bc1f08891126e116c4f487c505da1b9475d5055941e280c4fd863320a949ae2df839b0f49317e62f83649c4718fc37c866f0ce246047114c5f97c6317c53c520787461e9262fd2070ee6177c58480b918be1f642df87a50746012409581c1231b2f748c6866ea4d348a41b989fca40f1f643ce85bf18bf2964523896313b6268c5199207140a03d462f525d8c7e1be43378671230208541069056a48318fc37c866f0ce24604108820720ad48e68c0866ea4630834586522fa4023ddc3704ddf87461e7a6bbc1ed1bbd0d961b28a8498bf0c541b48c5e98c31f742df8d7692870c541b98c6086cb250c1b24e6f90f2382a6cac4cb14dd250e53f8a7d12860e541cf83a1204a29a48c3916114f1250e52387d917c648bc6ca8a471cde29f4523839b0746250a1b2ca4706ca48c2835c30704d609b40ed906b043a121415d8d2286cb29fc53e8be30fb21e942df85b306c92d5e183826b04da076c12082e705ca1d9c30d848286cb011c4b189db140a29a453c9179062a132c07a923906ca08845ab9154a47318ac43b887b11662ba42b98575099e2f346768ae6a4632f8c3ec87a5245f16fc2d98e6f8b8639ba914c36906da2802737ca7f12c6276c53e8a59140a481c5348a790c560f8418a837315be21dc5da8b83110631a45cb8e051cde0ed290ec81b1c15317e705887918bd38c67188e0a81c702d40ba80e2a42f05dc2ef51dd86e2477220cc7b9082a2bdc2ee43c58f9e1ee43da83c5083147e626f8564959b2b348e051cd85ca0902333c6672381470e00d91c18b7215fa5bdcb7b0d01452615982b5069d3b9e0078ee697c700a45f18a7f00522f8c8a4412f81ba0e6c2de812ea32f31bc47751918b7a24fa8a4c0290d5e452453e4745997603d41bb87451191250e4b189db134628745198a5912860df4217928ea293291c01491610d6a45228c3ca1d22aa28cc3ad926b140945ce3ec86b500920e840e285bf026218947dd81a324814526534914914f145960e285bf02623eec0d1847ea29318ac2658a1d22f2315c47b8ae910fe452463f507f91de32c2082c01702092f8e2ef85b920fe2f8c2c151618efa45462d985a3130a17728a4ca4722aa0c541b2858f102944fe38e8a8ca2671c74539511f8ade427288cc36b147d37ae6f58c569cc30c541f089e908563982886c2150ce9442e0bb8066a1c314a493f50c7947218ac51d4423949a0f8452f42af95b20abc21150c5872208141a850b1872244ca850c40f23e942461c8834aa11f337c55350558996410e66f8aeb18ad3d1631f8f4497c706545f15001948e45546ab4ffd9a723d127f6c31511653cb61c289549deb27ac4af89d69dcf004400988d086b31a1c1ac88189da70c541da4ec19ade01041794e378386188a708d1970f5937c600790551bfa37c446883e71d1132d60ab8cb51fad372e36e877707ad37163ba834a9b5f1dd406c91649b5703fc01d4d219a4236aa6a1ce1521c932f616f81e1048131e606d8582985b0dbc3cb4bd5851a07aa5a4ccc90f692c4605280c691b71bf446d4281864a0a0257fc32507a92bbe32c8b4918e127060d38dc491970b841e8488b861e2062421c8f320f91f9e281853b0e7a15923a2c87f06c5160613e83ce89fb1ee44a387b5176633240bb90e084ef41f4221848084c70e441078262805309dc01484fd0bde41e4614923489fb00a43e98b1084ef49bc01441bf87b60e0422d415994920c3c51a40298052056488f81bf0052056427e925d223222542c089eb136625cc5388aa515161b9c3c287e31242247c5da8b83165a31a413b8cc10f3238ac0b8888b188607cc1958ad30aea20622c0c58117b2423c2658cef0f0a2484493891f176a2ff45748b2d17aa257c5e68e2b15dd) (q (ReplayFast.packedGroup 6 0x15b43008767026711c431140e5821604cc041923701ca03a426f40e585fe1f6435780e517a60b8c83e8277079e070c3ba8bdd1a461e72099c10b026612fc15bc0e900920adc26fca33061a137a2c0ca8914de2a749068a22897f1abc6308047033a388c39d860104bf15742ee42339a3a2f72099d079021603940748049046604cc15b921715c2041c680915f097e3b1c57d825f20fa0f3c18584df94f229fc534918714f9097e032825e897f15b43ec910f0036450c31184df03861f9c03342b7a066180c9444133826624443bb92171ffa4a548af423381ca41e43ec8c61242e2b8411981071a02457c2b687670ebe0c1438c825fa286140c8984233a42e4a548af856d04be1d7a074c7d90d6a41ac62f804681cb1f643578c61008e0674072856f20fa08cc3b080e9060a24d410b8325079d08ce2b7907d17ba1d5c0e1814f1ee605fa074c6af19aa4b6c33840e58ebe1c345ee907d0386053c0bf86230c4e11fc8eb80e5199e1804074419d8fb20e7c5ab8f6282171f6415b8751063e042c39882e305d20f3c7d5856f1a123db2085c7d916b608cc3a882b7097e0b6c170810b24aa4aac0ce81330c963eac7eb807e821714dc3b08fab02163f5c0308580897f021c26e89411f5615bc75c85ef1b9625047d5856f097d250618f8ba1079e053c0ab8ff3242512fe04384dd0fb21d9c3af82d7097e49523a8c2b70ea21cc492a47518ea2400c3a885ef056e021c26e823300922d6c3ec89410c2e15bc3078dcb010e49743ce877521be260400b8fc8930326040958b0901ce05f446550df8eea1dcc1458cf292831d442f782b7010e137483c8b5b0fb225046e5c611051604cc25f90df1b96055c96f49418ece1d7c16b82f9097e3b1c38c92af0a6614e41e78fd70eee0c9491d44bf8dfa34e425f814f21e24b7a3a8c2b716b61f6497092e525c6456c3a89255010e137404191eb12822b8403f52e3a5c642e2972c2b7010e13745ad8ae11d72456c96f9254a5c30adc11987d925c20b6c9718760a5c33ae42b790790fb24b842ef814f00ce0be43b082eb255e345411e52df9a9e250403f4eb98fb23db22c0c2bb22cd0ade15b92cf08950ade90b82b70e36160475c872f24a90ade11992df25ca0c2415b82b505562de492a52e5a5ca15b48af52e5a42e1f643b292e384be49527b6cf6d0b7e187257dcd3315f60064008913189be44c296fd217252a495296ed2bb14ad485e300860322bd3ae65f890148b03021494a873a84671f6435a8c5f008e08cc2f786010c06472c17e858107321e94135860f05ce1d9a2c0d0790fb21ad462f82330bde180430191cb008e2d6c2c08f29242e1b9452c8a851466343c657458185fa180c30086b520f21f642c0879d0c1e1d9c3b4901925c6099c1928b01857608722c0c2fd0d6a1dd497192170a6e16043ba8eb907ae0a2c76342338fb21ad462f804725ba0bf4580839904d609b4119820f15c24b7a580d2dd16b641e42ef814f25ca34e42ee84f114fe2964540915316014b963ec92170e361cc42ee84f114b22a04580ca8514fa2c045194581829e019c9578580a5c7020c04382e320320f5c1e78267029e479a96ec7d90d6a317c967915f0ada3db2927c2db0ecd32d600c8d8496b732d42f78b5aa31b1be431f8eea996b1f6465a856d25ba3db631181c70bbd32d6965924f25ba46348af87d915c23db465a820d042a4b7a970cae1050e09f496fd14300fd3db67d584090ade3db28c6d2dd0d5e1f641d2918d0f3d4b7635787d90b7e1e748c6c7730bbe053c8c6524f8d5e1f6462f804722be0bf45e9924f05fa1abc5ee8067242e084480c8266a5b7126c25b52d998c20e840e285bf1f761acc02452898742071494452d782f212128b2c7dd0742459296ac04704d94b46968866f0a66019a969cf4308b94b4633982bb0cdd4b3e0aa91d6a59b0c341b48e2ca52b4a540aa8ae10f2601f294ac083010a4a52965c1550bbd4b2617386e2a58f454c53f40e9864e055c00780bf119605f407452c592ee26dc4f78ad6a58725bc4d789e715ad4b0601f803b0b5533fe1cf87db19fd4afe4918a4e9a0b1ad46824cb5863e484c0a788ca935b0c7c3bc8e1d007e055c65a860b135a003c05f83431195403e321900e9197232c1ea52bd8ed21d7c16e8308a57729c48998bf0a5731b9c51e52b785fa09aa70ec3251c3949de10e9276a56b08840f68266a5670d7c65591f09a0b0e8c68252b186d20dc450a479786d21e5a957c2bd084d4ab629c84be9c5b38b43d752a98a22178a46dc3190fd1067618f864d051a4aac0ce872f002205541ea88db1f5532d60ab8cb525521792955c73105160672954c50b1f554a9e31f831f041a2f52952c061042a2c3a950c39b25414a8e359839920bd4a8618f8fab1f5a0d2c10a80d900cd4a7e75b8290a53b03dc7f5529b8d5e3892218c431083549a6186836924d248720f8ca1d06fa45540f85299806e00cc01a8ec4a52b144c8db44cd899a12aa93cc7c70f8610a438d8d4ea43b0c34219836924393ff628892791ff94a46289828d00f94a3e07c80f715814a2e69c9140a51316fc7dd436586ca291a93fc37100f13b7e3598eb29c4b18fc71243659dbe0d9293ec7df05fe1be43988760a4d3425c03c52078d6a481a92ec3a50f49490607a8a02a46f31840e283a10b7e1ad40248fbaa0d7) (ReplayFast.packedGroup 6 0x7a40e389d50e361e7c19e83411fe6305c3e24c3f87aa0f3c0cf8f28982f10a41e791f093ab1a5c34d86490476275416c82bb0ec107a626d90a5010e42d20e3c6a90ef61f643ce85b90fe62d4c9358b251b52446c76d8777182e042c0f4871b0e661cd40e38c3f2065071e07181c7257a3d6c0d0860c83d31a6c11d82d905ca0b7c29b81e8982f45cc3bd86a90fb2446c3ce85b9164a305c8cd8a46982f1aa43bd87d90f3a16e452392a30ef61aa45a987d90fe61e742dc8da9164a49ac3cf83671da604d476d8629266a47b434d823b05b2305c80185df19ef33dc53c51ed8e3647b299ad1f1062a1dc443f933526613b4e8f88ed3266b088434d93338e36478a8f8c43923e13b4e99888771706220c7698a4d14aa1e6452853319aae46741b1511b8642446a995ca9315361b9c54b532792e22a1a95ec34f229e101c2b792bca5df10cc52e52a38d521dec31e9327003208346dd92a325de1cfc3ce85b916194a8e3ec863d0d524c9c106832125461dec6108019164a2c346cb90a509b642d639990b4a64f1f6431e932b0ef61aa43f993270f3e125c60c833d16094cbe5f88a5ca65b17c43e5532b8c7a1aa43bd803d06464a8c99287d9264e429426d932904762502994c2dd182d4c9e31e8ed925dd4b8e3bd92ef0e664b8a992c6a926471dec5a94b4b8d6a2d2a80ece8517ce02146674c4b861a312a6e6ceb7203a0f42625c3db1b9a312a990c5af0afe4c8474251f5a3ea019a742c5af0efa3a145d553218b5e4c8404281a517ce4252990cccf0b054c7e1158feaa63b13142648ac082230c3447188eb0e12216c4398feb04a6044419a531b8c7622ca718c3f11c614c6625b84db0afa3b3298bc9810a2d3b3e22d845d05de3b3a964cddb25914c563bb84a0a627098c03342fb846e0bec13550d1a13a43440335311870e0c4c061833499132ed47ea81f319122e0c3168cc10f32438419583f9116620146d08df2a61f07b491786290cb14c362ab85630c491f4620987d10f6d4c2e2d3810117bd2fce3bd8bf2a6130c7c1a58fad01be4c1e15d8066a60b0dfc2198e6f0fe940165299005147d348631e8d3a830f088434d4185830e06141af47d78fae3482981c44101f230b2980c373142125b637f896d0ec14bfe10a86709c2f1a9c759415f8306057c70b49d187fe274497483cea5fb1bb437788049213004c007801112114bee50c838f14014be631e90d8a5ef18b452f52f5893a136a79bca79148e343c79b8418a5e721042cc52f18e1e1d8a977c63d0d461a5a5efc00f17bd4bb60a081cd077107860f0823aa5d708ac12a494d8c922532974c2ad0521374e1f08dd2a08b18f482252e791ca4b42972cb0f0422019a1eec3dd10054b8e352863d15f54b864f48a46884b11f4241907d213a0af40bd8424a5bf0fcc96152db87b63a2296cc4c10d354b361828760a597046c4e141258902049423e52c190ee3faa48dc9cb1236271a5e7caa3179e2aa2122ca91142629041c38244956341345588a3ea55f0dbc1bd89fc9f4f08347d352ab955a18b4551529f948a293488a8a48a3e73ddc8f94dbf842a36fa94ace350bbd4a4e0238266a4a70124094524fa32e290291dc643041619c291bc0dd06a148365528a8d14e64834513522388fe488c2415233954629047e28a2aa42f356c578519794aa45d45334ac38c8e2b0c009518795562a843738aaea19708dc8655165846e1a6a8adc3f125994546315830d18ae07e48cb51478c5644ca686c3e11a1a21da8a1c5bd0749198e71d86df1c76198c37151339f321dbc7615131a466293a836cf9909961dac65d4f99899608ac1bb80f51fee315a66ac7391f312c265868d85042e019425b43c58f9e0f1212fc7390dc5042e1b28cd51612191c3248645021605540d3910e82170d943548cd50fb2042c836921682170d943bd8cd50d52400c3ec860104be44c4007810b05ae305a898c36519aa2c24324864724a5443e041807d064e40ca878cc21002141b639a82ff182e14dc30b8276961333542f783650ef61aa4835906d064a308400881a718162c2285fc43314cd41b61b28cd50c061dec354906b15fa41b401e800f1fae042a836c77b0d5241ac009873505ba1f648018766a0d7157c2b18696a0674a7c1eb42dd85ba0b6434c50038c1e18543ce4fd785be0b8c34c4cd586ca33543248647252533561b2877b19aa1aa47eb4ffd94722a244878a0a9faf26042ee4cd586ca1dec3548cd518424b2c0084cd586ca1dec3548cd49f930a1437f86dc99ab2b8466a4f6d8e363ae63e28e238866296243ac06310e9372e0438d23810a112a57ecafb178e2bf434c403d807a00fc34e4cd58bba177c0aa8afb093a00fa561c4d51585331e18f8b0497bf004c00892c096b70c3451c4b57a17e2572584c699047207848a3906c95f71a7480c8696930315742ac869692831a642b0869c9223132c66347e789be24423a8d13314e119863ec86b518bd137e032909886cb03943be85ff22a10ade07183d484bf3ca4927844a833b18cc363410b864e2f7a072c3650216039418f8ccb07fe0e541a5825f056e011c07183d51fe61ad40ce42b798c2459435a804884bf1f641ca825f088a0ffc66592d9041a085407186610bc6460494d425f87fe2b2423f81c501c5039608580e5088a110c15b87d90d5e457c300825f097f))) (q (ReplayFast.packedGroup 6 0x37f41868f87185a1f1438d87270cf619fc62a89e5182e2e6478883590af2357a62ac7d300521efc3b083d91e992e4e01390150866167a3ebd0990111167e0088013001e00fc6e186ab164e1a6a04bc71b0dbd009e0088013001e025c85687d7012e42b401390170fbe0c1c0098011001e17bc5c9859f0f8632043e38c7f0e362424214888d0c32120473b907c936316b44d84b93812e42b40098011001e0d5c04b90ad0026004400789b0804f1f7c1838097215a0044009800f007e009c7478dc30d56439c3bf8d5316ae099c1c8863d043a2f7c15d860f0ed11f5e88983578b5a246204bc58b119a37bc0088013001e00fc6e1809706ae022455a89210fae406c5c985ef18aa1a9c31e869b0d3a1c6c3ba8eb90f8a2b1c6fe8429111a1f9c4054c558022004c007803f0072009c00e802f1b8623448738bf3072224246448dfc97e71aac7b54b93801e0044009803f1b861f0c38d86ab0d351f5e0098011001e1f5c48c4ab5919a1e146f743578be215c44668def0022004c007803f007200740178dc30f0a248448f8b2d16662e643e18f47031e1c6c16a869b157e1a9c1ab88d0812f24044668def202e025c4f2892f9f7a3d5a04bc901202e132c4668def0026004400780271b8600a43c28927123e2ba43848b2d060e09ac1c8839d1bfa3e2468c80f5121e1f0404b4915861e2e4a218c36106c60c6418b8430919b24040098011001e2fcc7c489150cc2233248ad15f17e63e242de800f0022004c7ce90ad007e245477392e3202e132c357892f202a10cc1158c552086315c44688f710fe3e1c6fe8ab5096a4a8262ac22b06e2132c0098011001e00e400e802f0c521dac3b686370c6618d403c890910f621f437c8b9515d2210433886890b323c8c0f68dd1251d2fce0088013001e00fc48a8ee725c6405c8af8f9d215a24bc80a8c55250a2d66899876b1d85245600780110026457c7ce90ad125e40545ac8f8918aa4a148a390170ef624bc80a800f0022004c8af8f9d215a2d647c48c55250a451c80b86a901ea00fc6d48909195e24543e68bf321160e92657c92f202a071c3738caf1bf93e763be90b498ab457c4979015002600440078f9d122a1f3427e89e50ae217c46468c549f3b1ad48af892f202a004c008800f0072007401787d90b721e941cc8dfd178b0c349824b598fb2003c008801322be16f47ce90ad0c9e24bc80a8027178a405c2659207250a04bc1b891511bf924be6e180130022003c0138b59250a43ec6fe81c7125e1abc48088d122ce42b43be90b522bd459e80b862b0456004c008800f09962f3447a88411eae02241b291911f123e643b78cba925f370c0098011001e009c5ac90fb1bfa0e540e39017250a1f6c59287a50ee61df485691491202132c11589e51eae23145748bcd19621a2477389090e361be494d86db125e46028a4c5b906c92d6635a8b58a1f70044009800f12324a1487d877b0efa405c856890106d61f6c265911b1f120e842de87a522a21abc773511b84560dac18680f520da229c7f550fba50a0c343ed80130022003c85a8d61215a3e2448085b90f3a2f14357901711a218ac7cc50b58b5e26c27cec77d13613db62198369061a38c279fc0db038204aa6a9cd530efe1a7279bcc610fba38541ca87a49ca30044009800f007e3a3c85685831aa6440c889857f1362405c2f784b50eea31fc640888d1212472c83e87c30f8e1c6c2148fc90d3e0f421abc0f706ae39426a4c7d51a913c4e009800f00221e0c3c0871b007e370c34d86a31dcd202e856880b0bf21f0a62ad0791119202e856891f0e124c0c484830d124218e41b7800f0022004c01c801d005e202c1b0835d01ee10fc55f87e50c7622cc2c787c2901742b448f87092606242418689210c720dbc3ba800f0022004c01c801d005e31543b5863b1a7e2afc3f280f7185a32ac214888d206604d440580c1018624648518f8898ab18e4459857118aa2afc21f8e950b1e1f2a31cc5730c7222ca62ac8af11f622cc62a857503a61f920cac77f202e0ffc1e787730026003c38d871d1212065487d927a832b2b241ff815b032a018c0ba847b0a2a453c7f986f90db53b6629a86229da716ec2bd4ebf81be3b3201dc10101fe43c401d45a18efe16840d28afa98071df46014d519e7e35426b9c77b0c7a3b646b94eb98eea1dcc1c8905e9d3f1dd406f8f9c9c5f104c3858f128f1f31840e2878e8e3f13e438f86c4982f0c343848819185a0d742bc85771d3d2756259858683130e440c447f3834a04c202fc7ab00be36ca1efceaf1d7d0f7613883b286830f7c1ee433d8c8e125c76d41e98f9a422a0e3d1730ef61aa43ec87f3038e00643238edb093a07a4396869904763f5c37141e9a5461aa43bd87d90f3a16e45a9926b164a07a40858a47150a46645408a7d083238bc3cc41e98ef61aa45a987d925461e742dc833d0fe6071c00c86471db6130400b926b164a33dc1a081e90e361a6411d82dd0a6e1d8476391671e6d0d0695187d90d5249ac3bd8b530fe61e742dc81c70032191c67b833d002e1e7c1b38b251d721c6c34c822104760b7429b87610e323b1c15e9167242647c41858ebd26610cf60e3877b0d521f643f980190f3e1e742dc92a3164a0cf41a2821922920aec7b6876083d31f1493a843325ed071e3bd86a925461f643f98b2516a6) (q (ReplayFast.packedGroup 6 0x2ed401c801d005e3c5c62186a311a224043168c6882a723346f789b120361e144908bb5004e4a140a982ab12121a3c9338ee70fae065480b863d0022004c007803f0d462d5a3ebc195202e23346f7877f10151a3e155890902a623346f789b120361e144908bb5032a405c01392850022004c007803f1b861c6c34d86a324ce2342155c2ab0f8617bc34787d717be42b23ebc1530022003c0098195202e191434790131b8600fc34e82ab0f8617bc1948f75011224642ee86cd00364a542dd857e8d1f0aac3e185ef0f8a10a44469015032a405c0098011001e1dd43bf90ad1eea1f9c04442ab832a405c3228027250a23346f78153070a26c480d8785123e2cb4384892117722e0c5da80110026003c01f8039003a00bc6e1871b12ba3dbc8569303061a34bc155868f1e1e3aa40fc8d37066a200c4028ded157e20842a58d19018d1a3e38d8195202e19140088013001e00fc4ae88cd1bde370c7b78f12855723346f78785123e1c240139285070a0c3469790ad260624840098011001e00e400e802f0f8215346168abf01ee163c4598de11e25054e4468195202e0044009800f02a61f143e3871b0bde1a348568b9901120aac484868f1d32404a347c7731f924262155c8cd1bde26c480d878502a61f1c0ca90170f8a1c6c2f7868d215a17ec0088013001e00fc6e1869b111a0ebc4908b83176a009c9428039005e3c5c44486a311a21e646608fd502e207dc1fd4153a02a22346fe83ff00263e8c4668def1362406c3c28921032a405c008800f0852054c38d87c30bde1f5c3b9877f0d1e0f3c8568f750112473c4848291254a0aaa3ebc9b12036054c38d8195202e223421487c30bde1cb438d800f0022004c1d788cd1bde1e144908b83176a065480b8027250a00fc01c801d12121f5c76d86a311a224043cc8cc11faa18b4634817103ee3bfa3ebc909119a37bc3c28921032a405c0098011001e18f43eb82aba4c223420a9c00f1bfa00440098429202a22341ff8fa3075e23346f789b120361e144908b83176a065480b803f007200740a9901321aa18a474c864511a20f3c148879919820a540b890e11dfd054e0ca90170022004c007803f1b861a6c6fe8429202a22341ff8fa3119a37bc3c2891f165a1dfc56483cf215a054c3eb82911a66053c03282ab0036274428b857f1f9e17720a9c195202e0044009800f007e370c34d8fa31bfa0a140a989e502b63d1c03180f51dfa3e22446c0130022003c4468439156b004c0078011111a23346f78785123e1c240ca9017004e4a1401f8dc30f8a1f1c38d85ef0d361a348568ab51bfa0de418a8adf1f1248fc48c4ab5802600444668def1362406c0ca9017004e0ca43518df087fb0cd4198816d05520ff24d8c9b1185240524d8c00f0022004c0ca901708662fc438d87c70bde1a348568b9901121f4c27e89188923010445d4195919a37bc0139285032a40541c5878d123e1c244938ae90022004c0078039003a00bc115843320ea0d8c03c876d06322fa42a487c50d0e06443948abf09221f92365c379045635fa0cac0110026003c48c88cd1bde009c9428785123e1c244938ae9002600440078039003a00bc1bc822b0a9206543b6830d062a0c6418b8abb1bfa2234394840b1f121b2c3f48811088203c41b146cb832a23346f78027250a08ac3c2892715d21db43438491898a24020cac8cd1bde009c9428785124e2ba448f822b0a920de40ca87091242004c008800f0072007401788b323463c4431586370c6a10fc773849110221b2c3f4454997b21c9c2a486888d9742b40139285119a37bc3c2891f0e1208ac1bc836101da3e242d88e5089233c447198de7102106564668def004e4a143c2891f0e12249c574876b0d9606542488c568d971dbc0139285119a37bc055837918ed06564d887750ee623346f78027250a1e144938ae9123e2ad4484876f0e1219e40098011001e00e400e802f18aa1f0c5ec87c70e361ca4214878106f23c4463f8811111a1fa4679819504de1b2c6fe4c55919a37bc01392850f0a249c5748b938ede1dac55d87c1234526c63b588cd1bde009c9428785124e2ba40098011001e00e400e89b1215a379c2ba8573172617ec2c69052972723340078011002626c485685730aea37bc01392850f0a379c4938ae90ed600e400e87c71202132c6778687031e36224d8c0110026003c4d84ab5804e32c49424045923e1c241158379124e2ba4341876d06c20d740c786350d1238fc5968b95190e03d407b841b15a601145b347d7802600440078dfd1f4640cc0ad8061081234420afc5d70a421eaa013c027202a10cc0af459f8ae217c46ae8595091e13fa26fc4df250d0d5e1c08e0a82bf23346f78027202a2e4c80d87c50b3e405c3948ab5123e2e8c3e3892b048e1c2449088831706004c008800f00720074017837506ae223418a83e121123c4422e83b5102e32bc0af4357919a37bc0139015156a2ea40098011001e00e400e802f1726406c1ba8e0b1bfa1f1c2f78c55121206dc1ab8b990fad32be596870915be03d43b78319062e106c2cc43578f8e17bc0088013001e00fc74790ad06ae169262acc551cae167c80b4c55804e10cc80a4b93956a24ac123891f0e12249c57488cd1bde009c80a80130022003c01c801d005e0dd42198b93202e395c48486fb22e6) (ReplayFast.packedGroup 6 0x2d248458a34928f1dbc3b5857114da28845048f9915291fe66148039878a1aa435a851d0f9a00e451c8a2314be2a748ee8947153d00e61e286a90072298483c92be80730f1435a80390ff22fa450c822b06d635fc7478a428ff30f1435a8a15145e337c271d079145900e631583c50d521ad443d8ae909c6492c01c902e89c71f3428e83c50d6a1aa43fc8b6510f62ba45ca8877176a18ac50c822b18ae07e41b584e304a52d961e286b5169210cc3e5871d0072289a5a4c87b15d22e5443b8bb50c5608ac62b81f921e6138e2718b3c8ff329bc5188a1b14ae29c418681f906d608ac219807916ca21dc3728bb90ff21eda488c571122124565378a31148a286c52b891514e113f61e286a90f9a13f41b247cf8f722d242c14581810a020c39d43c58f9a16043ce85bf0f9a16043cf87b921160f149268bb3082e0e923caca5d085e292a01fc03f146d1c4e5138a1b225a287a2c0c3c5249a1f343dc8cc921163e7c37d86e50a3a237c812877b112a1df40728cf71166205447788e90b021d6c32b43c58f9e493437d87cd1f3e0f1484590250a3a1c4c3dc8cc90f2a1dec44a877d01ca33dc3b8887f1766105c20c8a468f2b1dec2c185870f2a16f40238f83003249da05fc0bf00f90f166ef87cd0f3a3e7c2d985b919ee0f1430183650c02400c4e88c01001d377e9268bb30f9a1ee420b8f9f0df61e746ef908b0a3a16cc2dc9025148e37943b8887f0831379653e862d15010a466f28a3883cf0f440f382909cf710e48b74c8d951617c454a48b19cf62a4a2a2c5f119191476385924c85b30b9c16c876084eb151413a8861116201dc2fb851c9f1307143ef84849c5f38bc82c8bb29ed7289c3738a229ecf12cc33a4f4d8c6e22cc0ea868699170e5c8754c5f81ea0ddc64587fa8f9f1f3c62f4f4589ae4be279ec0190c8648c2789c4b100cd3b9e2098bb30e261d4c96b8094990718f46414d7386121d8a584c321064601f2069c0d300f9135631e8d851ae62c2426a916a9dc328748aa927e9d93125c6b94d798c7e1be46bc4327864e01f241fd2f3107d35d600c86491ae932d608d811d013e03224a0c9410d3a35d48b58cb49d871cbc398800e9ad3412c70c4d558ef635a26a5ca2f192e28d2691c36b16c9129e3f284a710052d961868c5916ca2b725edc31f07a92c161d19292935b0c5475e8d5692331cdc6a54011863e00445ed86451609004648c877d063e021c14588cb079e0ba474d8011069e0d2c70e8779135a08646e1864b0b5e01946aa810b0a2926b6043831f1c3a1de42d482191b86192c4d680650a2a3552008c31f11963a6c04180b502ea038c00885ff17552f6e48c877d063e3a1c7f9828d069e1de4325807d016a0f44691800f093e2f6a48cc31f19960ffc1ca8ff306960f3c65783d50886003c05a81751232056a74cc1a7001d0d0e1a185829d1f1f347cf4e8787aa0f3c0cf844a8a7316e485585830af6035606a807c80bb18f460c86710a72017271bc921124e2e0c7868ae90f5a1ebc7f386f321092bfe1468afe95c318fc7a286f9231a1b6c36e800f15c24a4221dc72908761f126c5c7df1c6d1ce631a8d8a85d7003c11c90830e720baa728c6071e79392e32384d71bfb46f430285a1a20616848de4df18ce219bc10a84b500cd37be06f85829b870aec10c4d65a0d62bea5cdc6a71735354e86184d9001e0ffc2228151174131563228533209e3152688c77b164934367c8896e99a31dd41a44caf888a0f3a643c7370e72003a63bd05105c22ffe222800e97bf2a6c2f88a9097b7069c6684b9b8c7a417a03fc6ab060e099201ec07f007a0e445ef80dd068e011c3558ee080ff00f404085390a660e441a5834901ae081403e864709422e6c348877880fb01f403f4b9b807a020429c83911d9214cc32384a1008e0bec26a9111001d09a641c81b281030e446a6909d23e900f61c887770eea0c8419186ab007a09a45ed8081096614e476390d101ba0cfc5ff40818d560e44183858701ba0cfc96a407f810201fc00746958be231fa134cb9b067e0c843ba80df01ba035c3228391007a2ffc134869498ab1b3434b4bff8a721a56033804717fd09a63ba864519aa14cc7c984a10d2a011c1344b9b8c8a1aac5ef877519aa41845cd4bdfa0c242c25cdd0b10e5a3e4a5b7c72d0c8a1bf43b1852f0db52d5e6868d7e95d71bf42b7875e956b41f4222848093cb16fc79949d18e6a1ccc00749b18b8218824aeca151ab208ac67249198a2218242ee4909957e1fc4401890d1e1a1caa480c6451d0d23465278a6112862832446c0df00cd204e49088991f99202e303800e8b1f1c2463f858f19551f9e5b78caa8faf076c11d468f90823d1a346ccb115d61b2a26fc1f3000e3d9c198816d1ac90ade01980351fd50aae3e182d50f8d06561ce8b9a82a717c4409408994ba392c510403f973228d201cc7cf128d00be29c857e804f12e42c2401d86963fcc15b40138afe160c29c869e80230c7c0ad88cb08962e82007c195202e009c94288cd1bde0044009800f0072007401789b120361e145d48153089e0e2c2198bf11c161f1c55a871b1bfa17bc34690ad0be2022401f89090896137a01fc8cd1bde26c480d8785001e370c0088013032a405c0a984330f8e17bc5f8871b0d1a42b42fd803f0d36009c942838b013224ac12389cd1242)))) (q (q (ReplayFast.packedGroup 6 0x3d0c0d95043945a265c5299025243d40ce1b7830d1e212cfe3938b3e9a570c341b783f91a5630ea811c6ab207d4086219835693eb17dc4fa4f3b8e523cec7e9501b838a1f7c0ca5017831e1f1a5bfc5b916fd40563388215041a14e2809c0c111bd400e4c8807c932f265c5238f338b723cca415c4a3008237bc2c1819b0182159c415811898e716f472748eb98e623aa7fac5bf17d93e7e0e190209aef2b743b68aba932f265c5234bbd8d5e2c724cbc997145a1f645de86af149e3e7c50b822b1b2e29245229191099627fc8ce837700822d6482e8a4310a2228c592825309d61dcc6bb4997807229545de86af149e3e7c50b822b132e1f6c6cb8a491f9e27fc88d8a449f9f16f47fa499792ae273c4cb8a4323e2350a7cfcfcf1f3e29227e7cfcf073228b41d1839f13fe290c4ab89cf132e00e45e28a549f9f1f645de86b31f9b16e43d24fa38c8201f26efc5b91ec6377c6b04bbd977a292401c8a55148e255c4e789970b721f647d186b51ec619843d28a4313fe0e645e28a2c9f47285c5278a4d148e16e45de8a490c5629142658c5711ea21047ab8a4b0b0649448e04bbd9f3e2ef450b4f9f8efa1ad45a94bbd948e16bc3be8a4f149a08ac5de85ef212a2eac26080eb0fb22f343d088ef11ee0d9c6c8887f145a0d8c65b91f0977b293c1158a470b5e1df45268bbd01d616a42608bcd11de36445168cb713312ef65278a470456291412185af0efa26643ed8d1f177a1e844ff902520460d9c0208b768f4716f43d1467d8eda19f41b04f9d8a9a0b244064ad79e1a3f9c56b4ceb886e33aa7c9c4350f893e1e4278230894f378432b865503e6129a381c7031be13c860c6819322f53c760de862287bb0c543f487e51022380c1ee4ecf8b76160c2bd80d0825f18ac0974ebd87123b3a60bc36f182d350e1b48d4282230ddc0884e8f8b163af2680c329242d312e1b48c4a867b006419e471f8c661c7a0adc151221d055e3018d0081af0c84747407d81ae01f20a5c14b00f905160a2807c82a3054403e40cd819a01f2068c0d100f9033e067807c81cf055c03e40b7816e01f205ac0b500f9027604e807c802f005c0734015802a056a782ca2b214e29da773ca1314562ebc53b410797e2041c52e4ee1864e15020bdc17b02e62bfa083cf7514b502ee05d81069d7b48542cb8c3324813a3e10681ea992332444c3807c9c6710a423f414d829a01f26f4cfa901a60d2a193c325064d03e685e90d4808b0de4493891f008a2ba43848b2d20ba315c07c876b0eda38cc6f48d2f10213a3601e8e169cdf01247464ddf80921e3e3be83a10f1d1fce265857102a718cc0a9478f838a4a243f9878e9b230c34315836b1b21366e115885310ee23bc1278f1125021524650497984560dac4bc4d7b82762b5a6a1ce6f1f0d34f61b8830d1a7901d603980750e5534f60fc8b6499930c340fc8dd6998b1dec5958cfd0d4a18f42de8be509ab13546bd894081ff03fc8544b659c160fc469e46ad8d6a1ab42dc87d90f4a2d943564cad990232b45a34b6587460e645b24cad8bde130484a47f98eee32b43fc4c9f93a21a6a5b2c8df164f350c8e0491587462452356c6ad07460d9448ac5bf1e411ab61b2877b19fe0d9448a86ad26452be65939048922b24540858039204a29644b189db13462a1453c8a05260a28ca48ac1c706c90c8e19083228ff3191c324807c8fa319243bc47cd89ae25f2172c2e5047d1eee0de851d8c0e188227ec7d909f31e7478e87a0878b3c149148a2e86470c8c8618eda83d313e483d412f8996327c61940398f760f1435a80490d5214740f48c290ff23a3c57c812f122a30a43fc83c50d6a147402481e915f204bc01c86a91d1e13f43e68b650be21f42600c5f114411fe661487f903d20f1435a851d0f9a29f45348a1d14b218ac6008a79180628cc5a481f09803132c8219079148d1fe661483c50d5229fc3fc8af9999207a23fcc3c50d5229fc0f484fd0d6a012428e812f191a00e20f4c1e91d1e13f41e286a915f229fc9908c8d0ff12be68128c010f760f1435a862b198a29a450e8a0514661d6c8aa838315f133161e286a92642300431590250f761ad46cd8a1b143e33144fd4d9b878a1aa49908c010c5640943dd822b1b3629ac5188a0301ea0dac75e83609b370f143549321180218ac8128d9b13fa36c67cc8a349b370f143549321180218ac81287bb09fa07e43fc836b1b3628242f88a069b3708ac57cc04115f130061e286a90d6a147451c8a2314de2a7453e8a0b2642446c54447d19526288454a8a5d146e0c341158371169201e23ddc3c50d52300453f8a690a3a29f435a87cd0fa229643dd875b072a104c77387b68fa328743b78ee1169245cc51947bb98020f1435a86a909fa29fc8aa896314d2147453e8a1d19ee1f3468f8a0506ee01041298853176a1eec6d887d114651eee27e8c0114f6268c4ed83c50d6a287428e8a7d03f20e0c3548a7f14d21dbc3b587a7176a2ee462c865906620cd42548db1055203143dd8a470ede1dac6ce88051b4208946cd4c019d1e13f41e286b500921aa428e87cd185230042de8cc916ca04bc2b880391526288451b8a950b1a0dac8a84cc98b7a1f343be8c030f4200e42f78bab0242160a600c7cd078a1aa428e86b51d1e30a427e894726422d9652d8a8914d6287c5458a4919be) (q (ReplayFast.packedGroup 6 0x6c9318bf5100622dc126883b1886235c4188be924ca2e8c3e2837515662484493891f125622645fe8709048e01c4039806f1dda0b4c164876f062a0c6418b8fe108b6117c569813f0f5206c408980f50bfa175c85a848b09dd01c600d9263156624ac123891f0e12249c5fe8be924ca2e8c1ba867917ea459c87d8f4303223c4422f8fe106320c5c85a80351886200c4258ad3116e08c4126824909da1224277401b80e2006c0de87df0e362b1c3e1918d0bde055e3118133837a1f7c3a6856f1569006e03881810106006c3d386790dca1f7c7da875f0ec23dac8458f4b0ade0c143738067136e27bc3c58927123e2e543848f6920ee10a421c918d20fa051c0f383d280e3006c3728d6480371b9465380710036058c2f7849302ae2a7c4f781630f4e1aac7b5908b0f16249c5ca891f0e1201c47b4813312422ee43c1867922ce060487c8439231a175484c926d061a0fe40fc90fb066a17e406090a91d9a42f20abc1630bde1e9c3558f6b21161e2c4938b95123e1c240388f69026624845dc8ba90f06459c373854703021af487d85f90e4642a48ff87df037a055c42185d508fe04041d546bd9a5642642ea918d08720c541f58e628bab0554564454782c617bc65380710dca006c249c9d121aa003a0b1c7a70d563dac8458ca70f16249c5ca891f0e1201c47b486e5003604cc4908bb922ce1f0c3e38c7f088246340b186ef0dce1c8c961815d1a5642641ff831f15920f3c0aa8ff3001e2b0c0738649181a019c2b585030a75058e3d386ab1ed6422c653878b123e1f1c22087c3124e2e543848f690cf226dc4f78163001e14f4456416380e21aac6538c7f231a1f0c38d81330f0602140aa8ac924da0f641e88fbf0eee1dd419386a1093a41cc8db4071a1d6329c7d0800f03021e9c99586ab1ed6422c85a878b123e249c5fe892111322ee43c1867922ce0aac3e18c7f231a058c87d806d00e23804391908512ee2a7c3798805217a102c84c926d061a137c3d48da1204d058e02585e91876058c2ea85d30926151c35e84ff136e378a875cca71f42003c0c087a7265604cc3558f6b211642d43c58929175a247c3848927172a24845dc91670bea1f7c0de8f6921f634ac2f4909918760f640b4816d08fe0e4c8af4f699dda10fc18a87c51ed246327d0c53d0f4e4cac355908b0f16248444c91670fbe43ac15587c7088243ec2f48c3b02c617542e984f10ae23e8485450eb8ada1e9c99585ef0be237e685491110c3904ce65386e5085237e422289d1001e1f1c2f787df0ada04cc3b250d58ada43ac2ac90d49ed342d4776822705920c3412a90990082421420590bc9bf310a43558f6b0f4e422c653878b123e1c2433c918d1bf226dc4f78f691aae089c83b4f69830211326fcd18d22ce0c542148787089a247c5d481810e12398c5d18eed07d643ca653c7a70d56422c33c91670582329c21484430f0e247c5d487091746463418a8f1121f6012c1f58e6321f1329e17f8083010e1e9c355908b0dca1e1c48f87091bf242a43bf8f69088240cc3e390990fbe477c2f785f70ade329c995909d0a2e12048b7861b038645fa8c6ca510dce29328b7c31f17420f3c3bc82870c8e039a87cc9b720ed3da66fc90a90efe1e9c355908b0f0e24845dc82ff0582020c8b386e50fbe477c2b790f921f6057469580672132103c83d84810726185c30d8f690b0642f287cc6e523be15bc3d386ab2116020c04390b51ed645bc2f785f5194e43e49954df98f4e1aac84582ff058242d47b591670dca33b48ef856f1bf243ec2fc916f8fbe1e1c4938bfd05fe31fc3e18e010e46421452881c504ed37e63ef878712522eb44908bb902ba34ac0339099081e41ec24083930356421407a8df8a2cf1bc43768a9ea2bf3054842480b8c0a202a8a8c1bb0261451e4e88bc70d3544ce3b08d450e75444e54e86e715493fde7fb86a922253fde85e8e47210a2a7444a85b91ec63dac1158ff7225b3b7485480f5216a3e64265876f1d893fde3d38e470b723d8c7b5908b210a2a7454f909916b63fdc854911b21693fde11585b90afe3a1465880eb1fed391e3c186611ed61e9c8c38a9d1c8e08ac1d0839b2132297c4f3896f135e49946a14e478f4e461c85e8e470fb2377c0934f4b8f4e1b946b29113230e42d42b785670fbe2a7c37689e712de3ed43b0908b1ed6012418280670f16057449392fd17fa227485e84ad008242142dd8f3f034a00b2771c393213a0364771847e9acb1f7c4e88f4b1ac9444e3bd8b7f217944462d690bca21f1f7c30286071acb274400782ff0ec1136618b931a81ff1dfc88185a3020203fc6b2403b89ae13643bf803aa1f743cc54f86f3258943ce37786e7258543ae3ef856d238a18047398503215943563ef853b21a339cc856cd8b00cd422e8568f6b21160de48c350c38dce1bcc4f78ad715493c062fd8f00a1532a343738a88a117430c854908b0fb601242df878f1fe9430e8568f6b06d6426285eca810dce29f285aca730dce29ba856ca2b215a0dac52050ad9456422c1bc918723222a12854d0a914560dc453350a99ed642a41b88a5ea1533dac373837114c5426695c8a38a117422c51583771425422e7b58377210b283c3738a0aa0f71f7c84e847f08fa070c829c30500cd41462d684d90b453cae5ec87271e55412e7458e36a093) (ReplayFast.packedGroup 6 0x2484493891f12562ba4384824719be28b40798a37133a34c465885491fba40bc04c89cd06c61c6c5f480f10bde24245708a3881e7247c5968709145e28fc11589cb12a6103451a80f50ae21ff40798430881b28bc5f5892715d2247c384840d01d608ac4ce835d0eda1a1c26084950b491036115899d06c50d061d28a3f13fa28bc9588a151396254c4c983410a8610345208d7d124224ac5c18899048e35bc51a899d20ea42245f489f5174602644e685ef16c603ac1af83630ede0c641138807157e20dc40187e5027e179c27985d696c71dfc5b18a329c03088448c4d6f923e138e5968522881b0d046a5854306820e9451f8a2f25622854698877f0e36103451c8a2f20ea267433c89cb12a6264c5d189f509c60b4c40890771b4240ec59ad0792049138e6bf84e2881b1f4c822840d044235fc5164543874a28fc43f892b1af9148e2f88c7c86830e9451f8a2f256228541a08b3513fa03d451f8d31145e26744e5895313261fd483a83630ede0c641698d7d123e2cb45998ced157e1f942618a30868328d43bf83a5147e285451792b11a6226744fe8d6f0c8a1de4518830b0e36272c4a9899300821e34493891f12562e545fe8709048e01e46978f07216e08847b784c109ae13b427583270a86148c5168abf06823af26b7ca3f256228544e58993147a1c943918a3100821e344948bad0f8e35bc40b43a5874a3ccc5194df98efa378e2d98bbc874b285451d83a513fa28bc5188b59146a1df42d98db18fb21e826becab3145d34c64ce87c49a572c243bc4d058b661df481885a90c0e333c0828026998f3eac0084ca78c8a331a60bce4b0c8a46d25fac1df0ef12c660be83d295df17bc3104ac38bd2201246bcb59141d22b6033861d0a6a15fa425c2e92355210e51889fd1b6228522f9c1bd001d17561b5837713f9165e6be89408a030f6474344958b5a28ca249c48911de32b2244cbb50caa128c7d241638fb23f32079c5710be603cc2cb40a9a16a1e9c00d8163230e01bc9318493112a2fd43c2892717522ba493880a900d210dc1ab90990912421491f90bc8913006c3d38163230e01bc93180a9086e1f1489186f30926395c1c68099091102a6249806f24c63f7400d8895124e2ba459f927112422e0c054858b22ce43ec02583f50f5e17a440b861081531e9c2ea801b02c6461c0379263092622545fa916721521e1426592991242249c48f8efb1bce2ff45748b2d12be3d347bc912f168e33ac6428d25157e02a445787e50a02129424a47b3886e4b4a2eac06f24c61e9c0b1918700362acc4958247123e1c244938ae906ea1dbc249889522ce499459f8c4f1e223bb404c8fdb25891226249801b0f4e058c8c3889500de498c1c6878d124e2ba459f92711256091c4948bad12422fd48b389ef153e200c56b8f3b10ca10dc0d687c71d82117a0b1c163215212242ea90bc8d7b3f2c3d745d580364c82244c16321521df42db848921321f645f6448982c642a424484a31f4a42f2244c06f24c60fc400d8e4702c642a444a8aef03f234147b5424d80c6066e2b7819a82c701bc3d381632656499400d83650f8e17bc8ca91c082c701bc9328b9880df42f43d38163230e1f6c2278493003622547fb85b90dce1bcc6ef8f63136e42147b5908b045601bc0f3c30d03f236446cd4163a16a058c18381e70bde42d43e384290f861c6c0b187df0dca45042b7861704c21204241909906ce09320f3c1e702c642d2131c6ef1902395c7518b4682c7006c3d3908b0f0e249c2498b951ed6058c842878300821adc13182ed25d5098e3c3892715d2006c44a84930fbe1b943b0871b1575079e0f381bd0386122421483070f4e058c3ef87830926006c44a8bf50dca011c3c2892715d249c43e287c71cae1c6c89189ef1f6a4504014856f0ada4cac033800f178e17dc221826303ae412a244c3070f4e058c84287df0f06124c00d889522ce1b942448367070e11f484c83d9213a0ffc2b7918d22821da438d8029265642d43c28921124e2e0c57487af167e10ec3e285e9087a43ea244c1e7038606f40b187df0926006c44a8bf522ce12242b7856d00ce098485a8047001e0a5484c878d05822484493891f17062ba438492711e5617544f78a9f0d7a0fe481990c28d7b249c574801b112a1e9c2498f2b24e21e0c5fa87b300524cac71b86bd1ea51ece18386e505b2403413346bd89262fd42208e368bab1b9c640871d1cae2d1c4f387ed03263a8c40b85478bd234c2249c01b2225122618387a70fbe1e0c00d86e522821da438d802926563dd46fc41e7860e1f7c0f384810906014c1b390990c4609361ec830d17ea459c2b7907d231a1e3421c908718762d845788ba91cc60a9c0b78b1883cf079c3c484290f4e058c84287df0f06006c44a8bf50dca247c3e387c517461c6c8918fb50dce00a44db89ef154a4cac2fb904b182e0f64028909883cf058c1bd908482c71f7c85e802d0dca006c3ef81c50bde42f42dd878302c61f0c38d86270b761f7c2b7856d0d6e01243b0830505fe019c00781a51e7d058e3ef81c50bde2e740ca41138ae21eca037d12d2131006e3d3801b230e3ccc85e401b8036498c1ba926500de026400d8ab324c501be00d926522ce2e8c037806900d643ea037c01b24ca498c1ba8ab300de24ac1238fda80e31dfc828406fa2ce))) (q (ReplayFast.packedGroup 6 0x26ec29e808501d2008c4f68b8307ce3ffc3d786e50a5a0a9c2068a990bd235b43d28aab1f1e3b0c0fc8765060e28a22f0c0e9004602244f68b8307ce3ffc3d7852d054e10342a8898b141217542f48f8f100a07e431d455181d22e0c7ff82a707ce1ebc296802313da2ee418783871a5a1e1c6f984391bf510363728fa30052350405443dd8ada1f7c07481ed17060f747ff86e50ebe1cbc2b180a9081a03a45c18fff054e0f9c3d7852d004627b45dc830f140a0e1c61c84391a5a421c6f943dd81122a0c0448a110ada02143ef80e903da27b44418bb907ce0c3c678843906da04d476581cd05321a4c2068aa112aa28a418385510ece1cbc4e88aab0bc20f72349ca110fbe17bc30086051a8e2a6454783070ae2317c514440d8ada1f7c2068d450cee0c1425a90ac881b362c5ee429d838a0a7219bc5cd1be50a762b68d450ece351c7ad40e993da2e0c1f387af1ffe14b45dc830f066e0084206864f02de03a47c7829d11061a4a411cb831ffe220c1878693916610e43608eca81d32e0c187888301d10a765dc830f07ce0cdc5c187af02de3ffc66189ed11060294349829d1c0a0ee40c585cd028220d441089168d2702940b7852d00421fbc4118916881b2ee418783e7066e2e0c3d7816f0042330c20680a50d26245e1b680c6903b3b0c36e469397060f9c3d78fff0a5a27b4441830f103a208c41887ef053a38141dc843d0b9a0502206cbb9061e0f9c19b8b830f5e05bc7ff852d0042330c04489ed116610341c380c313762a8476b8916881b0c3c5c18fff01521ae45dc83e7066e330c0448329081a46ec550440d97060f9c3d7816f1ffe14b401089ed11060c3c75487ef1012208c430840c8c772e0c1f387af0bd23ffc29689ed11060c3c349863a961b39c4765463b813622ca2eac9ed17060f9c7ff87af0bd2175497e43e397063ffc37783e70f321ebc29689ed17720c3c5978b1b066638348718df301824bf42518d8d0b06211c2dd85d5000a00c44c583e303fd175629689ed11060f9c18785d50d2622ca2eac63b0dde1752560c60f17f11c7e4dd897b15810f7647d8883137625ec54c8aa71b1a04ec09e8d6707ba1bb438f49138d623ed23d2c08912f626ec4f688831d9644ec13881391af517564418d8d0d821752349c5cd1b4207348b045d59ace0ee204dc2a721660742044c09b0b7202245dc83e7061e1f64349891314be1abc3d283670ba9244e04d80890d262ee41f3830f122628641b58954922716e41948661078a397a349c09b07ce0c3c5dc85b91ec61f646ef82b50bab404c19942b5865217541b689fa81d310e4702409b856a026c1b2877b06521f740748a7d171a1a9431e8b8109a903a615a809b06ca2ee4194864f0d5231840748a050d260e0c50e42b58112296204dc08914b2026c5dc82b506ce0e7c58d81ed0d2629f4352863d18322c3400c8ec88d271a4c58d42b581361f746aa409b813602245dc830f14b229f453f86af18c22e045028cf706da244c58d8a8103da35e204dca7f01120c3c31588b314b229ec5c18c7b0fb633dc4418bb907ce1e9c1878329075e17342d983b51ec610a43ad8a1d056a3964661408991062e0c1878ac5085e30ac3728ecb227609bc625864f01523f3c0448a7f06ca18ac8188a7a811310bc4418089061e026c6e94089861e2e0c6158ac50dca220c2178ecb04de312c32780a91f9e44ec2278bb907ce022459b87730dba1b843978f7d0b0e03041b483328113193c5dc830f06520ebc044903b22612cde35a87d9166d3f3e322854898972e0c562830f110610bc7028c2b0a5a27b489d816517720da4597880912061bd476586c100b62354624cb831856220c217913b02ca2b14296830f116617342f549ed93da274c4ed8c4913e6023c46f80c1189527b64ed8c4913e602340478bb90fb6414458d81ed210a271c0fc89e70d5e365c7e789df138603d44f69176a10b3d8c35a839f060e16f496a50518fb6377c1b689c298932ee41f3830f189203048fd504b90be0b3281dc62b206317344594f358d563ed2624c9db0b0e128c1b78c4896f7132c38e8b7a9d03128c624c787124e2ff473f41d18ca207421f1c38307ce3a4c62483e3100200dc4938bfd1d0136f629585290f6114960208dbd1e6a149c29287b0a01b17a461d4ff7930e01f27e6c3e118753f2e13b800e9f471a8c0144fa18d5600a27b5c3e505990c6e318831b10313da60b4816d02393d36068858484c71bb41314f4b857205f40334d299a5229e279dc0d50b053b06193877886870d0c008420b8416019a751c4b31dc13a167d28cd3024304847424e7d9b2223ba737c0d10b0539ae3b78f989c8f06f455a42b587420714241847f21ea0ad4033817d1cdd391636e86e10aba145271bc08722d5369e96c85989afb157c34d4d6f8c7a3aca66fc07d06952dae08790c096c7191c324807c966b10dc0d690c095c717c462f4ae19cd63d1a4eac3a116d524262dc8cb68ffb29844d989eb12e6392469e45498e5a1b722a1c5431196177c2f1855b001d150e0aa8ae289e70fdc7228eaa892b10d46d3443193ea203478b8e7c883b12cc58443a5874a0d32206c0c7000e10721d2c9d516110d063218fa281e728541d28a3f068228ec0798a41133a2cd48d140f3942a0e9451f8341147608ac4fe8a2f2562272c4a98993228a) (q (ReplayFast.packedGroup 6 0xd2420989d28a4b19d42518e7e884310844e1838f0a5e27dc77c834f13a60f64292452f8842270c1c781eb069e0f6456a86e51b7602a2210c52f07260d32206cb850f0907ae048808d081a07ac2108d1113e60de43c38927172a2ff4396825504421a6c260808d012613b44eb454381ea046a22ccdbb03da14e2210c9d308b210844f94459838e07aa184c43323c907ae2a481eb1b72279a0f5c1eb1396090c32783090ef627cc1c28d6b1672246a184c40d0c8a090c4808fd703c107ae39689cb061227dc206864500da01ac034804f009601342e692c303f2153c0f583d908b2150c11089010ef62d844f9445987b202440478853172a27b444989cf19e62b64214840313a60df422c454f809a013c034806b00da012c20685cd25860c244fb87751b522404583849d04420c9c2a189cf000a214a0f5c04d009e01a4035806d009610342e692c30e5a272c18489f70c8a07ac110854310a622644f689cf07aa2c1c09a84f10dba34e42a7814f0efe278c4ef85710be217622a7cd39029e31522a1c1f90122023412841eb881a1cb42a4830913ee272c32289010d3607ac3bd86dd160e27cc37e8d39209e12740a682990a86273a2a4c645048624d42a7821f057615222e6c6f91f9d153e1218935081a38943368fce8a731e1c59c8dd486131034121803913e60c243ea852f93a610861c58091011e1e1c49582470866117a184c6450e5a1bec36e86db0ec21d7c4b682d70a5e0c2420a8d48881b14e4206853906ce10842a887a10a9e1f744e5837d13a515462dc89da8a9f32dc1b889d28a7314e435489f28a731084048808d0f0e249c5ca8bfd04aa0884322808d01261cb43508e0913ad14963c38ba7223913be06e89da88431a8c3bd877f13e6277c4eb837904860234049878b124e24a45ca8bfd175a246c27784a313b6161c04780c101ba3d944e1440d86f227ca1f1d169179d0f762c384a3261d0cde8fb91d6858718fc97f4299800a0e145a74207961202020ffc3931f11062e288818b1dd6003a0cac39117dd062e325864d01ce1ddc36c850b20fa0f520c1c1830bd2179c40441838f5e1eac1fa86f1101103a633880af840e084429c409ba44a2f72002c09b03062e0c1f380050f5e2ee41948d5b08420f8a04dcb8307ce022400287af1772090c04d904d1c19026e5c180051ffe0f9c3d7852d01d20a9c01189ed11060c3c3f7809b106e22cc0c5843d085e266c20680af000e4bb20c5cb8307ce1ebc07488831d9644ec0e685cd015d060e5c18089000a3ffc1f387af0a5a03a4153802313da220c532842f1d9644ec0b288090fde240c4698c49054e194436086f4800b022400289bb030603a401189ed11062e0c1f38fff0f5e0a9c296818b08723b2c0e6819503f23e3c074802317063ffc1f387af0a5a0a9c4f685d51be506565c18fff07ce1ebc29680e9054e008c4f68805011226ec187809b0c7602bc459418b91062ee41f387a7061e0ca41d7815d02ca38341da83670fbe07142149222800b2ee45c183e70f5e00141b78e0c815f03a45c18fff054e0f9c3d7852d13da008c4048861100a211c3f7883711060c3c0ff8799059a02bc0a0807303162c32002c0e900462e0c7ff83e70f5e14b415389ed0306220c18783290fbe0714210809b000a22cc6ac819508520cdc89d4183889e02242928a1103060a62134c63316f5060e04483e701d22ee418783830666030453a80411d2634b40f78023110633c454189bb1d9a2a3c8bb80f510fa2eb4420811b0986060c5698268853302242928a1106da14940448a1117720f9c1878e931a5a26ec16183dd01d2008c4f68883170633c421c8ecb039a0a642a787b10aa220146f988470fd217340ff862f116515465c183e7061e27b404480e907ba0b0c2928bb9142234b474983331506220c67884391d96073414c854f0f620304514830703da0ca41d7851b0bce154441a885f028206040398f21001e39c473d8aa7046e4a4a2a8c9bb0046211c3f481ff090e193c7bf454f94520c1c4dd87df03da1b947da804704ce40640c0854f0de21bb45508ddd1555153e01187ef100a026c41b87e9116615dc0a0452597722e0c1f387af08420dbc1f1ce0d000b0c3c4f680e900462e0c1f387af1ffe14b404d88b3054e202443088831be610342e6800513460f8c166442181d22e0c7ff82a707ce1ebc296802313da220c5dc8f2d08720e1489d8e0d1f1e0cdc41142c381d2008c4f68bb917060f9c18782c31ffe1ebc29682a708423cb421c83851c1a1e1c7c78ba91cc510860448551131627ec2068fa1141110360748b831ffe0a9c1f387af0a5a008c4f6863b15850b0e0748023011227b44418b83176a0f9c18789bb1422108454c82c314521ac43558aa114ea2a9c0fd81f30e7218ac4598c691b42359c42f8805059a17a463242c3811203a42108a9913da2ee45c183e7061e07e41c18aa11a5a3a4c351840d14ea2a9c6de85e700821ec42938521058613242fa87270a9e228c27442c3811203a42108bb9061e0f9c0fc8aa117062a644f683831a5a3a4c20685e70f621bb40fa8023137607bc3518aa70e721fa442f8883059a04ec56988b50fca29d40208dbd1c06362438f8ecb0586095442c88a90a4910867d18fa108422a82206c9bb004607e45678aa10d461ce455343dd8fbe15b41ee85e10112) (ReplayFast.packedGroup 6 0x86c046822104d2364c7e9871b197a1e1c48f870900ba271c0c58429239a0d744de830d0806272c5ed81752189062e026804f00d201ac036804b01224b0c10d808d044209a46c98fd30e36353c1208083010e077c4e98cbd08420f6483e83ff0dfa272c36f818b061a3df487189da88430134027806900d601b402580912586086c046822104d2364c7e9871b197a0f4c1e78b790eee0c9c37e86ff0dc6126434f858713b5077e026804f00d201ac036804b01224b0c10d808d044209a46c98fd30e3632f43c3892b048e247c3848cdd223a10844e783d908520f3c5bc831f0df6272c0ef89f684d3086c3c3892b048e247c38482690612274a134c08d0442086c13484599afe273a134c05d138e1aac1838b6f0e5a191404682371f92019c3ef81c30ece2ad40494091843601744e3809113b611644e982690dca1c2c3868bdd13ee14bc6a883f1139e272c10980df229d09a622c89d300ba271c358806d00d601a4027804b009a09a44e58eb31ade18fc6c98c4f2589116602e89c70d621f7c1838bd3081a27dc0468221043611643728bdd03861e2456a891f07b21c2412c8481139610a488444bf92422e0c61a87ac88b31f7c02e89c7060e02347da8d450ed21c6c80c8133158e273a206c70b226909a60468221061210cc907889084a3128c2bf40938ada003a047c0051bb102364eb8093011a086c3c6892717fa13b42608929175a10344ef825100ba271c047826913b617bc2d685a901d62fa43e3811b13a610a4277440d93ae162c128821b00ba271c046809313b61e24493892917fa2eb473f8ef509da103425184c1138616ec3558d750d3a191c7a6426993be275c128821b011a023c04984ed13b613042d185b104d216aa184c21b06110c8e1a0858684a30c8c4e7825113ae01a4035804d00da012c0278d930872086c3c38927123e2ff43848ac71aae19fc34942518646273c4eb8459123e094222cc77f13be10e410d87c7011a024c3848cab0b2609444938bfd09d90c8e19184290842274c2218445001e1e0c02e89c708b2277c3c08b9913c61aac4e887df097d116621089d300ba271c036806b00d2013c025804d0efe364c1838e5713de3b0c302856d2282362c69c43238646275c10d805d138e10844e98789124e247c4948bfd0e122eb422c84efa036270a22cc775043601744e3808d00da01ac034804f011e012c049804d023a103406089df0efe364c3e284ed0cfe0d7418689cb07fe4242210c21b15662e9c8f2432386462eb421043238646108649482508827052c033440d843602340478542864710cc4e988a9043601b40358069009e012c026892513ee1e244908b8317720c8c1ec83ff0f5a272c372830d066207b420692c30ca639fa206c7730a490c8e21989d30fbe0c8a19ec5bb2146036c85543238eea0f4421989d3043601744e3808d011e0c1c80d847d13860e4408d8e1501ea277c76689da84d303ac96542518f12086e02e89c706de0dec1ba89cb1386274c0e283070fbe406c0ff81eb885242742b78b690c4502963588bd280bb01744f9837900ba27cc59080a483bf0fc488e405d80ba077c73f8ef509463e944ed41df83be272c455885b00d201ac026806d0096013c02e8d93012202341b592ea83bf01a4035804d00da012c027805d1b26077c4e989d7045607ac034806b009a01b4025804f00ba364c048808d0126401c3be89df12be09a445589ef10b635e40f6825083d701a4035804d00da012c027805d1b264b0c315822b03be274c4eb8edd13be257c2658bc11145077e1b8830911222154052c06900d60134036804b009e01746c98091011a4baa02ec0a513960174026806d009e01ac025806903d64b14121854913e60c8c961863b13ee153c0ef821a86471a8c05289cb0a9227cc2ea805d0eea090c191870b13ee0a6429c89cf03da0c9c19e8c18864715244f985d508b10296210805d063e273c2ea8091011e029419189d2814b02941c98243082610344fb4413814a07ac2ea804d00da013c035804b00d24b1429c878703da24845c184ef1b764b0c209879889df1e1c4908b830dca1eb4209c3d909de0d42206c4130faa38bc3db432388563dec22f40a5838e270c4f9805d1612121c0f583290baa0c2c026806d009e01ac0258069258a090c4c18091011a251429c8787124e24a45ca8bad04aa072c19186a3258618b477d840d014a1fac06443238eea1ddc046808f0646150c4ef45d58baa01741b589cb06e2274c1bc89f30eea49122eac3771385017602e854913e5017602e81ed06f214e202ec04d00da013c035804b00d207ac962805d139615244f985d513ee18ec2f089e68d27023404984ec8c770e140fc9267179637522f0c6a3183215244f9805d13960e1474045d580ba272c2a489f30a9f0e14026806d009e01ac02580691c424b0c0fc85388a933ccc4ed452f9e82447202ec05d0843071c4f9440d871e2eec046808f071e047202ec04d009e01a4035806d0096017496181eb0a5e27dc21092c50f0a103449583d9048e0d2406083670a92153a02ec42101820234047863d0d4601741b3878912522eb4587811d01b2270a2a4c08d011e0d9c1c987891762270a297c52f08420304046808f0f0a24a44958bad048e04744e1854906920e4c2a7c30913a515261ec8413223a274a297c3670716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4402131c04b04c52166014804b1e3d10c6014804b0861079e01481e683d3012c01481e8894f012c01484a690ab012c0148f9c908f00a46cd4827809600a456b4823809600a469e48178052012c6a14811809600a45b240458052012c02242758052012c13a44df8096137a406c04b00522b3a404c02900964c721abc04b00520d5a2cfc04b0052167a403c02900963db2402c029009638c2401c02900963af23fec04b005232221fec04b07f91246014804b09211fc6025802917891fbe0258c1a8fd7012c97e47e9809643f23f2c02918c51f560258d9c8f93012c014921c8f6f00a402592688f4f012c77f47a5805232823c6c04b0052205a361c04b005222ea360c04b005241da356c0290096359a34fc04b0052382a34ec0291dad1a4e014804b1e2d04de0258029026d1a2602590708ccf00a402590268c77012c01490628c4b00a40258d5c8bc300a46d045d580523e522d8c04b1d2d106e025841a8b5300a46f04581809600a46cf45518052012c701454f809637ca2a4c0290096357a006c0290019151601487e48a8700a40258d808a7300a43f4452f80522b4a292c02900962afa277c02900962042275c04b00522032274c02900961fc223dc0290096201a03bc029009601da22cc04b0fdd1086025880880b7012c02d43378096201215dc04b10050a060258c4283bf012c6c4417580962b9a072c77d0ef603943ba877311be47042dc81df21ca49240ba8013057a0aec15883cf23821ab4172828101ce462c83985ef088618420bac77d0ef603948e081df21ca16e446f91c31e6e05d471d8d090bb905d60ba857b215648ec05a41df8efa1dec07285b923821dcc0ef86f90cce15ec25a8d7901d2405449a833683bf1df43bd80e50b72077c33086b502c60e644a441df8efa1dec07285b92382108463c81df21b910863be877b01ca47042dc8773129238ec6f78e191d8626e215ccc7f132d086e3b9866f096a12cc19b86710fb216e43be877b0eea160415c90ab0b0643fc0bc821a85731dec3ba82b9056630fc1e7844322650cde3b98e450dba3b0c19b923b1ad1077e3bd81df1d850c2686e91c0856f1abc5ee8df084374c34306862083bf16fc02487d90efa00e438d81bb03be086c31041078e36041a14dca3b144a09a63fe8aa8849b18ac5178cb91431086e3c085bf00921e3c0dd87750bde069c0d281a1025637343e441df83761f642df839b24d604c43a381a50c4906e61ff8cae8037006c55e418b8ae215120adc88d1efd05162bf824d0971048e2b88ae281570c54529408b83720404096403788860f4a019cdab025900c6025802911060c545638c7f087232ac7768f110a9a357c03b80ab014e21844598cf107760a6c3614029933e00a44dd89a3006200cc01b8785124e24a45fe8bad09d6128c04585bb1316161c060837b0231022e2bf89a280e31814038406d961237a201ac0d5028a05fa014c9a300523ccc4d940298052269c036877d006a18ac6f189ae806b00d493888f710fe048c01489a700da022c0ad40358052269c036808b132600d41cc815b96fa268a01ac99324e223dc4c7808b0052269c0368c03131621fc42d8035006200cc1bb825303da0d841b18315132e332c219899a82470d9c15b406d937619e401a803700da0dbc1ba83791326266c4c78091135e31445e6408b8fbe022a048c21307220c1c3588fa904da099404690ef239a011c091847a811b0e443588213060e09b47d48411161e190486b80cf008d022e4cd87d913760dd43ec89bb00db00d40198787124e247c574870920b649c2035c7d90c7e1be494d875f0ada3df436d402980d626ac2b88029006a00c4019803700da26ec2f8859d118a2ff45748bcd0d0e1a244d786290c661c6c4db86f90cde128c3ec875f0ace13a44cf406b80d626ec036c99f006a00cc01b8785124e247c5748b2d0d0e1dac642406b805219e41b288df018200e40b189bf06ce01ac91f8c611326266c15b8b73011501ae1b2816306ce237c0608035006200cc01b898b1e3204643b788bf104d00a601a8037005226ec03689af0c562f344778bb5134601ac56689aa80d700dc01a806d135e2f3447a8841006601aa036c0290d5e26ea035c571193900a633c8783005226ac2b88fbd1c9901a618b88da80bb0a341428151028e1424033404f81063a1a026c0391531012e02589f30aa2012c4f9804f00ba271c4ed8f6302c6274c1cc804c809f012c4f9805d0d6a271a026c9cb1cba01344fb83f106d244745e1808a809b012c01c89f28097023402e89c70442086c026804f00d201ac036804b0f0e249c574818b258a26a44f58235046e24ac123830913a60c1c48f870903be0244214835d06c61f1c18680eb0bde272c1ff815b13be03d40ff89c282b71dfc6a985aa8123086c3c3892b048e0c244e9891f0e12077c048892513ed0246046805d138e088410d804d009e01a4035806d009602449618787124e2ba40c592c5135227ac11a82371256091c18489d31242247c38481df11f62e0c66082690e361ccc4e887c31606056c2f784f10b8e46dc4f14269809a013c034806b00da012c04892c30f320f6402e89c70d56023411b830701271f7c2408767037a024a0efc08d0442086c22c418b84361e1c48f8709011a088422c81df13a60134027806900d601b402580912586) (q (ReplayFast.packedGroup 6 0xe8c3d149a784421c6c82243998fb20e622dbc44f265d0e8649a902c8733269c4d68a950b6e28241d08a5d00d22a6c357879f135e28dc1cc8a2113662a1c5ac8a6c936701a43578ed4935f28244b587f1150e365c53d49ad965616e453d45b7935a16dc54a49ad80d233f451083a114ba10cc4b5822b134e2a6c40b8a370d5e2f924d3c783009916de59585b719890e8603486af0f3e0e845048b25146e269c54a8b8b144229b453d911b1b2e2a1a4d5c06913a9269e352806913472dfc53d4599863e3bda0ddc76f162e2cb42cc40fd837603f4095499f86ee2b724cdc7110f7d264e04280830976006412047038c7e1c0a3e8c3210fa1263e03e8582931703741cb8213074923d625a88f4930701a42dc8bbc92bf018497882b3161d25264108336928f037c1a0910d00cd25165f3866e9237036c0bf44e1834a138248bc5ad1521240e3208643019d23d6386867691b707d41fb8b6091a708140ca48d18a5222a2455c2a5115305c42a748a795560dbc51e47b781521eaa3c7c4b31dc243923bec6ef0dda0a023bdcd59223228a23a8cdab0b4d1d1648f8b2d124e2ba42ccc3590b310ae61418066856f14e4277424d952a30cc53640e991a22a2a072ca350ae228da034c06904860932034c0e90efa03940348d29143a20b415c429f962e1c246bb425384a6095414dc29f0f4909363bd806914fe03a43be80e519ee01240a985bf0f1d086e1b4869f10f21eda0b1c52f0501054e50e8a0514f20c24534412f92c628143f88a3281d301a4711877d14f203945cc8a7a815f34a43e3406b85362a72034c7730b7201a4357806b01360cf4337923b096639ba035c06b02a604bc03486af02c60d9c3ec80390b7203943be877b0eea1dcc023925d01d21be45ee8583015e05f40bc86270eaa15b43ab85ef0c1a099c4998221132e47c4998917110ee21f4044884108a101ae0a9812f0fb216e4072877d0ef6377c7b1824d108608ac0358a3513fa28c44a384cb0e8901ae3be80e500d204bc0a987d91bbe16e47b18039056e093442186af02c60d9c3bd830d15ba21dc43d808915d2265c035821b14d629b43a8932c9087287c6008a1513f6286c48788a70eb10ade4548a2a849b1dec3be80e5025e054c3ec8ddf0b723d8c21c899700d60adc12688c911ee114410d8a6b14e6251c31987708437086c50f8cb11519114651a8a371eae28c215bc76d0ede0c3451a8a37146240bc2f88ca2849b16e47b18439132e01ac3ec8ddf02a604bc3be824d147a18cc421424d90fe216c2dc8f630fb2377c0a980690d5e058c1b3877d049a29ac5018a1b01ea4c7a126c5b91ec610e44cb806b08521f646ef815300d21abc0b1836701ca1df43bd87730436281c50f80410456094c12a81ed05da237c7b98b0e8437251c265821b223637ac3198a0e8437132c4fd8a2701ea18cc41f406b825e01a435780e500d61be46bc89350435054e03486af02c60d9c07287d90b721df43bd8a8b152a323453884511bbe3d8c5068a2501ea01047a388c9105e404c08c412f80d216e43b98def056d01a6072877d0ef604bc5458a9500d239245cc40698ef601a41e2812f144a48fc50683770efa2a2c07a80e5152a1dd445591c714e203040208e691e8d04be03483c50fb248fc072877d0ef61dd4126839502a608ac45591c7069207b47f9812f14d629bc50189470c560ddc469824f05da11f42428429033226b47c583d5132d234e3be8a6b0eea214c4288fed0e12265c61b8182825f01a41e28775049a0e54455834903da054c115923f0efa04bc5448a0700820ddc5df88c589464702455c5b91bde1f64072877d213a103c73b88ad115606f423b8af50c1904be11580e50ef6251c1848a09141617c40974309899608ac07a837719763b14464876d1e05054e03485b9078a48fc6f780e50efa1dec50f8a211802288c50d89470c56132c65181530e360c2451343c58d6a0e640b1424d81ca1df41e28a19049a287a1e2c069247e1df41e28a8914be282c5ac8a6e878b1dec034923f01ca0f1415a8a57192e29b21e2c77b00d216e46f7877d14b62fc492b871b06110ad631589470996315c47a88411976280464b8a08849b30045f4406981ca1f642dc877d0ef615fc2c184a3018222fc0348a8b1512296c51a8ddf1ec6281c50f822b03f2044459e40698ef61df407285b90b06030445f87d9049a19846ef8a6114be01a452b424d8ef61df407285b90b06030445f824d0ae2385415a8a61145e297c1e28a01061a18ac07a88d30ee10ad62dc85831c2a1dec3be80e50afe030445f824d0ae21f644628f63056a28ec4a990c713fa285407a83770456236c43f836106c60c5c18c8441087e106c76248db91ee458c3b842b58ae21dec15a88db141a03d446988c91e8d236e15a830d11b603d44fd8a0b03f218ac73c48db861a234c46487710b3a18ac6ca48d3861a1dd4439887f06660d7c65583d908520f444cb424d8fb216e4072877d0ef62a4c54a8a5d146e377c7b182b5264e2884115824c918b17bc2f886210c3a29740e281c30ade3eda45fc03911762fa45ef85f112d6201c51b48bb92ce2a444038a34915700bc03348a9952229dc509911b148109366c892c0830703d41bb836280d3132c1264029805201a2025c04b03051c7e025871e9147012c7c748938052012c810488d8096) (ReplayFast.packedGroup 6 0x1f1c2f78ced150e15b481e8a09010e06442fe8cab14960ffc1b187c50e361f7c58d8a95045628841838259072a070c69c4b1b8c8a33b40788a8706c61dfc7004185830a06ca586d1731535240e5258709009a2a6448183151dd917f646c8a7b009a2a641bd85fc95cf2e444c74ae3868e160a56cc1c50b7639dc63a909d04b20122569cf0109d52b3e3158f2b104d23660268a9906de28da196c657065a1eb23cac3071f1117f691f8a0887033fa418b835c859f0f6c1d7804d15320e0422787950d0a248c5d1814108ba116c7a182c908f623641678acf0bf90b3e0268c05153105061ed830f1122223c436888306660ecc8ba82cf031a02840b08140959f2b4c5674ad790c60bca569c04d15320e04525830f07b624845dc83331256091c441844f0f2a17ec22d845d22ea059c2ea80a11bed2b3e4918a4a959b01343c48a988c6f18dc29c4325864a2f52565ca85150630f452c4ac38f12401255fc9d1208919ce1c8867281fb034407e4ab3981a019a0ccc30708fa01447da819913a1044e316811293f72c24648415f8bce057a4fbc4a50ca90cee557833b1425233e92c92fa82bf233c49b815e93e7258c2f049ef8ada15bc3ef8261213a01440cc81c3178e4c4a4f6c38b04561e1c5658fe093d70fd491e49e7871e3702481ca0914960dec8bb8439062a235678388588ce730941098eb920be19cc58484b3092e011c75d897d0e36463a3dec90321ad09a63de8269154d1ef63de86e5153a07e446a901115512356296837d0f0e24845dc8bb503f225cc1f886f306623aac19c8311062619640b783370a7212945384269953a113c01c82688f7b2a740fc837d04860ca422787bd1d5e24dc4f38bb912421eb489088d493cf07e41be8eab1f8a3fbc46acaa700722aa23deca9d07b20fc45548039154e3f1444a86fb0f7917b602d88d50bd922fe45f89c293c70c1455a49df861a3a524edc3071dc9275e48f8709124235fc111803084671f7c358830704663ed24e9d2790c2119862ba817483cf22fc530812f0b72198450c836b1306297c42383f703cd22fe09785b900d21f643d0832909aa3a1409789d3065216e426a89d70b720ca40f88021117d275e2dc80690fb21e748e192251a7127560348f6093a704bc2dc80691ec227544e980a9158a24dc47888e7025e275c62c8a27195a1c4a4ebca9f195a44ba4eac9d301522b1449b8a9d0cc23ac45124661825e16e4194866109a9274e4c1812e92770fc449b8c2b0f5a0da42f4877c8f1f16e403491c10f1e15ec80780e683e33974403412f94b2258c53f81f1025e4554359c433102d04be359832900d219845a9812f14f107c60f88a7f06ca29ec52c896314fa18ac3e485c517d10da64fa8e8b09d507c653f8a59185624ec123893710f207c4659915b08660da43308b6b1409273e8bb8a0a9303260497a494d8c92191c067894c813f027c1af460585164a5a27ec00f0ada181481e44d580d213f2172cb99140d08fe31e86a500d2135211ec23d047e0b941738d4e85f70bec00749cb926a0f4a0a0c141106614924e3ce571145270e01c83a291db0d7c4768118937f05441e849b793ea0aac29243a387462a124d1cc9714cd0e8e53b89a307463ccc99049a393462a8c7998aa90c560e8c5098a910f4628ac7358308935b18ac73e8aba87470e8c0348e6d135a46445338a2b155208ac4d18aa314823fec5a48a76935f01a473649ad8d5201a42de8b1c9347260c54242df8bee1f2a0f0c2df03c10c861908fde918b27a473089370b9e206a006c00d1f0d134e1c9923688cb134c67c4385870a11923cdc12b02e602fa3c1c241197a1cc436e47498842219a35ac3370b6f1784459446583f22d321ccc3f106723aac0608c5d0cb10d0e42a845e856b0fcc67a8ad4809b0d0c4cb86b514420e64549878312d6013454d846514ba1e5415a8a3703f20c3c1be8810856b11943ec80691fea071c53d93210569119653d844f0f06013454d8343132e1ad45108399152601a47998909152a28dc1f38846868700e454d8343146e26b4462907d0fba113c1ec8343146e16dc01c8a9b0d6a28841cc8a9308ca1e6c3a48aeb0d522a54423c1f9061a0dac1988ccd17721bcc423474980d21d244d1479b8dfa15bc3ee91410ed23b0c0de84830f3639da232d07d0dfa111422184651d860e52462c343146e1ad45108399152626dc37288c50852348c4d748c580722a6c1a18a37135a1f642db89b71a72070c89586b500d23efc24082ed0ea623144ddc901152926de01c8a9b068628dc4d685b7137626dc221828b16f126ee01c8a9b068628dc4d687d90b6e3b0c3968445037a2a5424082ed118926de1a18039153628dc4d687d9072a0bb446289af935e2a52462c343146e1ad4510836b07322a4c0fc822b049e214c5da8b3d118a29ea1cad1410ada15bc723800e868729ec1ca839b07321ad42db801d0b720d0c15aca870d6a28841cc8a93038e2a5415a8a6c872b01a453d85b91b61007618f8069072a0ffc6659245121200722dbc069136e28dc2db8a5d121229ea2dbc9b7146e2a5c2db81c7152926de54b8399152600e454d86b51442499c4718b17135e26ce6588a94935f3ccc53d49ad94ba0e6454986b5144225ac97788228b6f1c742db46b58f4629ea1d1c6b507451e8e3ec85b900d21ad43ce43a380d2))) (q (ReplayFast.packedGroup 6 0x13454c83751875119e0268a99005629741ba8fcd14950a2637f8065050a3f2436f87770c96145404385011875078e2fe804d15322a4c0158a5d0f0e24845da8b831eba2a4c4b58a9701521edc3cc88d11329051e3b086150ec502c62ba88b2805700ac0268a99016228dc4b587df028e1b943a08467153617f40f187010c46362c0de8d3917ba27443c38a9715262b5454a89211e1a0a2445447018bde302c01544678e821d0c3ef8711176610540e184810c46104e17481a70ac6003a0f1c5fd028e1b940268abd1531051e53680b1146e051c5498467144207e402681e31536104c54c87df0f7e0f642028db51495119e0a381e31536104c5498701152a18ac0268a990fbe00ac38d80b1146e1efc1ec84051496119c187901b141230e4490892717722ba419987ed018229ec7668a8688cf051c0f18a9b0fbe1efc202802b05d2119c8d4835a88cf051c0f18a9b0fbe119c3df4701816228dc0268a9906de051c0f18a9b009a2a6454987df016228dc3df913507b210142b78a4b1f2e36dc510435b8fbe23cc89a41e3809a2a64549802b0e3617f43c387c3124e2ba40f18a950e5a0d6a0f1c7c5032618ac88a8fe71e561e320a3c1470e2e2a6a052c3070149055e6558f0701da05d20a3c157152e1f7c015871b009a2a640588a370bfa078c54a86a31aca06f40a346fb861a3bb20f1c5fd009a2a643c3863300561c6c4938ae910ae44e434084c90f861f140c7c19305a21e320abc7df00561c6c0268a99016228dc3808ec3153606f42fe81478f0e1f0c49085ef000a055c525402b816228dc3a2802b1536063c37d8233028e2a5c37c863f111224840028a4b0dae2de436d893500ba0f441938ab70ce9051e44481e3028e2a543a2818f0df608cc510870ba48e249a0a3c745031e1bec1198a2100562a6c3ef80b1146e013454c86a31aca1d7c3b0856f060a019c14c8a4b028e272c6dd41e3809a2a640158a9b0e8a1f7c0c786fb17ba070c24087530eae0bfc35c8233144202c451b82991496188c2f7880b19022a543878d130e161dd40f189408e170f3c4998d33001e34546be46fb80562a6c5498a6d0df60d6e1ad8a968df702c451b802b15361d145498889124200145258927172a063c2fe87df0df62de4385828b050a15b42b78395001e019c17683070eba051c51083d103f2093c0f08775045626ea385cb790dae2a4c026875f0eca0bb41838a210d6e07e4127864504421b6c02e83d10eea0c9c24e86a08df702c451b874500562a6c44489211706063c7548bb50fbe25ac3728d390f5a1eac0e18481060e2884126cf0f1151063e0158a9b016228dc0c7856f20fa292c00289211111063e1ec818f0dca00ac54d85fd009a2b5454c418f87b200ac54d85fd0fbe013454c80b1146e25ac3af8765060e11dc17f8a210f0e30ec14c8921124e247c5258b8315d22cb4311907d0bde202c28d8a87031e2a4c0fc8ea91a6e153a0c7c04d15321f1c4b586a314da2a541268cef1c562f64265876b0aea063c0ef868680571f7c37d8a9300561c2c83c90391226292c3518a95144201343468a988df722ac3ef8745009a2a640588a370f7e1b9437d8bb3152e070c316847f09020d9c18387e1144122ae3ef804d153202c451b83d9080a1054525856f0e221d941838e891441104e05888d880bb0a2c142805d001e14148238412911317f45664745809a2a640588a3706de02c451b804d153230a454d87450ada185c5258831800a2d3a3a2c7df009a2a6421480b1146e1e1c48f87090f8a1f1c2f78623061a3c446168d2f038a25c442c461788862ffa276c7450f150d6e316804d153217f43c38921176a2a4c6348b8312d62a5c3db879911563f520a1c4910e522d9c3e240b18fbe013454c80b10e361f142148ac714960ffc0c88a210f8617bc2fe8787124e2ba40a181bd02ad0646183839108f9050e76189d1028502c60c887df161a17f40268a990652113c4b587871242249c48f892917062ff45d6835b163a07fc5048903075e02c42b38a6d008e27bc5108041167613b426088310dca0e5489581ab0c36185c08d80eb0b4a4c9a418c787124e2e544908b83157a1eb429481710f4e0fee1528b208163013454c8b0d0bfa1e1c48f892117062c740ff8903063e0ebc504892715d22e543ef844f0ece45043728abd0f5a02c45498c250d461be45108143952a32c454b40b182e22ed4194896b164a07b415287a707f64384444876b0eda18c431788310a5e050c076922d01612c960b8804d153225ac58a865d152a14a435587a714da2884590c2a119b12c761ec909d0f5a15bc372914086b7013454c85fd0f0e247c4938b9505da0c1c5108a6d163a0d6c5438b2114120e4c56c8a7a9643013454c810d19b203d448181ed175e0c7c1ff922c963b0c1c02482ff060a013454c85fd0f0e247c3ef856d0ade003c84e8067037a3b8c4818147088a2e821adc2ff1016162c536830714420bb40268a990bfa1e1c4948bad124e2e540c887df207a282402089e7044e21641ad811b0356188a58dc6f1057506460268a99161a11043e381910f8a1c6c6768a87030217f43c3891f0e123c4465583630eda292c1108b1d1636003c221828b24552c760268a990bfa1e1c4908b83176a1f1438d896b152e395c54a877f208a2a4c3db8fd521c222ac3cc4b1b8882) (q (ReplayFast.packedGroup 6 0x42c08341098fba26aa083c069177a1abc5a985bf19ee054a05ec0110df218fc4e18013105a3b7c3f040119386004c0348011105a02f409787d919b628ca05ec9c3002600444168a590866258c3228ca71466205c1108af8803b2e6453c40118026042c0088a7f0c8a01a439687d90d522bac34b80bd0d3100464e18013021600a403486790fb200740978a59146610cc7fa8b9914f200442d98cc70812066a00ec9c300261f6453e8a1d22aa258c227801d146626ac3ad8a69061a0dac4238a0507f20fdc020811112f22ddc42880f1162e16044f040bd83c2413c37140bb8c8a0a2c7af8c5504bd01860f090c907a5004e0348e1d002602ec08481511d85004e05d8069130e192c1e680130dc2126470980bb00d2261c1e6864b00261b8424c831f0b7201842c240139a7202ec2dc8012817701a470e8109020e0f2c4c3831f01761b3c36683d3057a02f425784b300ce427c10e817d160e1cc439f87430e7a160c120879f160a450a05ec5870afe05f463940bb80d2041c08483cb130e02ec05e8f1b095e0ef403340bd80d2041c08483cb0176261c18f80618182393c0348987063e0184084871b007202f473684131eea00a205dc069020e04241e5864b00c21c6c46f817d01b605e41e980bb051647042be83c1001e2e240d443c18ac6155c30f40618212041c0348e1d00c20f040a583ca878316bc2bf80630966125c9128d0480c301840348e1d0212041c1e0806719a60f1c1e483cb864e301c76043c980d201841e0806719a6042438d89870c9612bc284831f08ca4804727800f02022e245d543c7816a261c325850915e50f0603080691c3a16bc08382850afe334c1e383bd8eee0c9c24c91b880c316bc08481070d9e426c1e98d390027018400941b5956e15fa084c3bd064e042455b91c082130ef41938109092e4702084c10905160f2c46686d307920ef41e683c1064e0c7c1429315095e019c45581b512350f5624b858687970f2c1e483bd063e01a42dc87d9214613e21e5c1090da60f241de8327063e1ddc4dc80db02f20f2c1ea44139176296a1ead3150afa13521e5c55f0aa623421e4c3bd064e0c7c08380690b722dfc3ee8e6d0afe160c7278ab70ea63dca1dec069020e353c4c387790a820ef41e885b9131e15fc7e3803910ea0f243ee90e8879301a423a84790f410ef603481071a9e261c05a88de8213041c6a7806902120ef41e3c987016a0f5a1dec109020e1ddc18f83270dc612642bf85bd1c9e385458c410980d2161c7518662820f01a408383c90796067c4c38109016a15041e38f2907790f1e0348107079204244c38541016a0f2c30b872f077b198c2c3410980d23872083c0691c3a01a408483bd130e192c1e3810708923ca437184991f49041e03483bd130e0f1c325810908960f5408386e287ab0ef424c91c0877b04241de8888821301a41ea810908d2118c72943d58c2e01a44c3864b0a1e0f1c37184130aae16e43ee8e388213111430b8069064e3b041ea8645050a1b4436c86d50ad602fc4d78cd3021115ae06a80b300ce15ac2aa80690a7615f43ee915c8ad72eac2b591f8877b01a418f8987077a0ffc80191c691a316e430f43bd80d20c7c4c38e1d1a0e326480180bf0346234479488d9050a0ef47b848d997b61b7c8308faa91a31b645ed8fab0a62161a225d2cf11b2112c46882e117b63eac28585e291b34aa430b48d180d238742f1851311132224455c5b909a922262de8e6e864b193419248339f564c223f0c1e714651efe0f785448e8b34d403347418042008c19c44fb932e294a27ac4fb09ea058a2a4cd1b1d0d0c766a7831f19e61be414486db00ba2e8214bc64d1fe102c620d83130161027e051809e806310bc2ea845710660aec14b831c800f2e8c18a8031000e152238bc3410cca496a388c6411ecd1c0618985388c2b1dfc34b45fd887e2f222c9c3ff063e0d3c1a583910431119e37783e915a906b60d680f1022d0b3e21b878c85273ddc6dd42899f5612d433a83470b0d078e2d690aa830f13ac7a486c2809b149c2958b3a805720243434029805629740148a9b20f2292c1679173146d00a60158a5d009a2a6453d8a6d06ea0a242338acd12422e0c2198099176a249c5fe891f0e122fa44b58ba906ae28dc3e2871b063e0a4c0c387ab0dca0fcc1ec8ba315d2164c54981e30de20a0419b85fd1d9a0d3c54381ed19da3d3c27580291a5d17f606f8067137a15bc03e8509156e14ea2c9c6e5005601344b5864f0a02037c1a080671142146c7418a211366228a280c34f0696084c90d4187805629741f983d914f629b40268a9912d61ea4454888d0a3614a403380df1d9a0d3c54381ed0cba139454984c10996164c54a8fe10d46061a149c04d153200ac52e843306ea25ac280892112560a4c5c182471fb61eb2233c04d153200ac52e843306ea25ac5258467062a0f843c3892105262e0c4418e04851300ac52e828907c217f4525428985120a540268a9900562974219837512d61e24149c92101322e0c149854e8bfb0a2414a804d153200ac52e837514da29ec4b583d907e222a451b831f0bfa2a4c3c381e312421bfc1428bb5187e1b743148c688513013454c802b14ba0dd453d84670a020f641f88a37063e17f40f18289050a30fa2fec31f00c201945ee821518d6453c1a088a08a03) (ReplayFast.packedGroup 6 0x45ea1e2c0111c1d0f0600891a6877b004463543ad80220eb21d5c01114510ea6008897a874f004453243a380222aaa1cfc01107510e6e00883a6870700441d5437d80222aba1b5c01114e90d960088a8e847f00442e0421d80222a0a0f7c011147d079e0088a1083bb00443c041c780222a9a0cdc0111541063600886b682a7293c6728a4c82a32ed42bf84a3203d0516133839d008d02b62e885d7031a02b2097c011155e295455192db145504864c08696821f132c27641098022424c9808a6480f700445478a5300f62842072c011151e29d451f89111541023e44a8787124223ec3638a27153e3f1451e406b89463f92034c327137d017636e805d0db500fe274890c807338f436f4011807e004401c80691211004601f8039011e00444cb80691dba491453c8a0500d628748bc83151a1e0ddc1af887d108241b40e38a7e80d701a467f803e807300fc0348cff01ca00e41d1803f00d61aa46308a050022265c519800510ee28741c1810922ee29e2084d32500d50396799806b80d60d944c180e5229201aa072c06b06ca00442c192510afd01ae072810900d629fa084c5b300d600444cb89c314660f9c01f844f00d22ef47b18a7d108e2872035c03f0fba01ac5be40e581ca1f7401f40e5805200fc0088997021e28d45198a3b01ca04242f885b913fa3d8c21c8c5f1085043e4e18029007e00444cb8069000a230408785710be2048453f8d611d1d0486014810f0022265c4e1800511823d5c047410f8022265c4e1800510ee00fc0348a791ac216e450387a108720db41cf8964811f29a40878a6b0b5e00fc008899700d2270c76e8e6d204a28c4501843906da023a087c03f0022265c03489c30fba39b448485b90f42280c8128a3108720d9c0028fc082170cfc7fb4107a37a138488140bd8eee2532044c13b076d00fe0088997007e296421780bd011228cc0e383650052041c4ea4089817a00fc4b18a59117e022448a8a048113270c00889970112223c43b83e1085e0dfc22e837f1956043c40340bd807e296405e8a33117e042c4f28a048217270c01f8011132e296450e80bd146602244478a69085e0f841be845b05de1174460830f117e258c59a932514f22e8c408880509de07bc061810f098614e205ec03f1386287452c80bd021628141c485b30022265c1f0842f12c601a40e38bbd06ca29fc53e802920022fc4115928d10f21c9c5ab88910de227d4401410b80d2042a05ec03f143a00fc4e18011132e01a405e810b8fb23fd205ec31514f229641f0842f12c61064502887710f22e0c441889113d22e5c7028ba319d6042a01fc011132e270c03485b91e66260c3ec87a30f3a1e841b3803f073647c405e812110ee21e45da8b83112231fc5d185ef17c600a44588c8d0be217dc753862b143e296c4b38a6b140e31a41f08802824300444cb83151c8232ac6e3920a807f16e403487d90f3a270c79981e70022265c51d8a2f085e00fc4f487c7126e17bc46180bd17c6114201fc011132e270c79981e7145e10bc03487d90b721e7437291c3017a00fa085c52d100502f63ec8b7d1e6601ae2d785831f4a0484990401386d60c347f58f0713be088c15b4011817a004c03489c303ce1f74008882d073e394a008c145017a0ca4008810b0b7201ac593858280d7004c4e180bd00d600440148151151628942b8812f112a02a46648a9c82a300a40348013138602f40f3810b16fe16e4035801102a215c450f913f135a1abc5444151802602f4186806b002204bc44a881515d248346588712825f01a400989c3017a079c08586af16fd042e0a2801300d6042c0974145817a270c00981e7061a01ac00880691cda042c4168cf7226e4b1c53f8ab9143902f605e8151145e29640a991910289054e05e815114b20f145174145817a0544500801314c201ac52d8a19028a00a42b8830914ad051605e815114b216e4517831f00d247043c7877909361f640a2415180d6004c008810902a228d451e8a3b146616e464085ef0be200a4714858282a3004c03580691212042c416812f99ee054c53f411183ba4ba205ec0bd021600a403580110026113c2198b9924ad02f601c83a3017a113c0358013002201a42dc81e70fb2275496e843324ae395c51e8a2717da235a05ec06b00262a2c227801100d200e41d185b903ce1f644ea87a1147628941b38bed2576283407a882b238101ae00980111bf2044409380bd0022004c0888151007237e4035812f0b5e18442f7909519a63e9449f901c82a302f4008801302a249cc088812f1bf200e41d180a9112a1c741158a6324ea12241b8887706c6368c46e4151822204bc0088df900720e8c0548013112a05445f8849314c50546088801315a1044609787db022104be0088df900720e8c00980bd112a4b1c4b18a8114fe287453e8abb24aa23bc76e87fd146504460098d1f264102f605e85af13a902f60098069105a270c2d9812f169628ca05dc0db1d9902be8178d3080df31f450540139e66004c52c843302161aa45aa80ae80274c940e3810b19ee20b450e8011150228cc11f8a7d0c5a332403789c2802301a4009810b002218fc05e86a50176044441687dd16ea2e042cb411180262964009810b0052044400880bd0d4a305c009810b005210cc00e41118866041e2d9801c817b02f40098a7f0022)))) (q (q (ReplayFast.packedGroup 6 0xe9c1b583a9039213ec1f0842b05c61ac4450898b04261d0c47a877b0682079c0238109036602741d2822104ce0c0c0338ecd02ba0d943be87e51f850e96215863319ba21dc43d888315d20ed41d986bf04e21a2c26484c50df50b8e21581c707560dc4224822b10ee2bb444191848393071c1d3867707560dc411581c70746104c0088aec836710ac0e4822d04e601f41d983a5110a0d9c43c8cdc833f0e8c372844b00da26241be83a703de126418683a90dca10cc40881ed1b761b4a036c19f00da15fa0cfc6e5089601b4641836b074616b42dd836503ce06cc62d837d0dda1034171819e881b071c265830919760eac46080910e2a07ba1e4c633099620fa0cfcc5b06fa1dbc2b985750b0e03040cf894703dd067e07a87df06d60db40cf886910e21c245d68adf02323d94214804103562e1c1d5419f9a5a0cd40f685bd1b76067a0d9c5bb03ce16b41b287df03661ed41be83c905c71dbc3b585bb03ce16b41b287df1d06071c7cc82e2836716ec0f385ad06ca1f7c0d98e83038e0c24171c0a5075506ce2dd81e70b5a0d94206907d213a06cc1be406d88960e8c37284b5081a0df437786ed05c616b42dd836503ce01b41e4d07d213a06ce27d81ef000a0db443b917680db16ec0f385ad06ca15f425a84b306d601b46dd83c9038e07bc88d819f85ce0eaa036c5bb03ce16b41b2857d096a0ea4335819f060e0c141d5806706ee01040ae81c302fe0aec41d815d0cd603d4227806d1aca06040a481b315c1067e07a87df1a8a1d843b488e50c1e186c24084850c2e0ba41b384fb001e45dc0cf887d0d1e1402171c44b0dca158425a87a3038e1f7c1d1801100da0b9c1d5822b196223dc43f82e30cbe19c43e68067057e1f7c3ae81bd038a079c1bb8d7f09f609f41ca800f0e8e2bd430e47cd83861d76240862108522d42338c7df060a1d7462681c30c4d0b8e25a84b30ce2190c17183051e76019a171c7df0ec244cc17482e309020afc8a542e78fbe276c35883071226011c89982e704cd01b625a87df0cd619940368307122616fc89982e91a3901b6332866b03da071c25a84b30fbe0e8c1d5822b196223dc42d806d0ec244cc174848108fa070c0e28df1070501b61768305049e019c1b3806d09251e8e25986a31b7635940de80830fbe188431389c1221e1d3418390a50d771f5c34d45618746112c25a86e520fa13ec3d185610d762b1a3d1c4b5213a41f427d87df0746160c7a58dbb038e39ec2f78b71005a15b470a88e50a01158625a840d06fa42740f7907d09f6001447788770fbe1b9463f85ef0be20d943d180eb0b4e16943bf84c1038e2f9c62b856112260eaa3d1c1ef0fbe32ac1b687a1805a079a225c6e51312112a3cfc34b069e084c1d6473d8efe3b6a0a2c327001e43c47eb873c80ff0c1c0a2807e8d4f1a9c31e8735046e0bf434d87630a1e19ba3cec6b10ef51e46358876922661d8417482e307a60f3c0a78777184616fa3c7c01108c51e060088ac688e73a0c351874320fa36ec3c08445088627443eb8c9f214a33a4239875e8f031a8c3a183271b76349c3a183270c7a0e841e8814b1be11dee3218cd68e871904259866e8e7f2e641b246778d62084c45087170ced1cf607383d68e631c4403e471f8fe60daa278c4f10bb904465ed88cb0221013e0418111009d1c1672b83a28c131824289800e8df714e409b46d98d0a0e9a36ac42f07461b4e72b81c68da317748f080288d9f071c008911506d5022635f80890d251aa63548a128d9b02a44f446b781ee15121ced2af2036124a1b8c37506e20eaa096c39d090a05f409646af978e2afa05ec63d017918362dd861e8bc717ec80b8cee863b18fc18e400186220002056c76f01590666355819883771db40dd40458996011202ec29700b903e686580f88b2f1dfc2cb45858efe16122e1c5c30c1900562e180148a2b170c28a45198b861462014c5e3005117762ee80288bbf177c014460ba3ee00a2073c0e7005105360a680288a1b14340144149829200a20a7c14f005105560aa80288a0f141c01446098c1600a2301c6030051180630080288bff17fc01445118a2200a2289c6090051140e28180288a17144c01444df8a1600a210dc4330435000600084de86b32c5c1ac436f86de1bea0ccc3910331129e7c884a6803f2c2400f415382a613ea14ec7df053915562aa8ac086ff0dfc59a46a99e0a0df2352cee706f91a5e4ae81ee8c3f1f4c3e74615892e4c62122c24506f91796919837c8ba3425c35945c18efe3d122dfc6b125c90dce1c78c14835b0dcc0d6404f995e013a2dec023101916e601187ee8b670e4c56c44658c9611922d7c63d1d19165e32390ba83730c7c0dc45858c8a24622c0c5bb1e7d15ae3228cd484bf191412f41d1854e0742161c7050585035e32180d68ac71dfc3e645578c7a385a2a9d1bb03350806100821c89cf139c1d4450f892e4412280c5e5005113e6322861481a70dec506401f80ce034c8be90b104310046008801e8677004419d44ed80222b0a270c0110a0113560088aca89370044453449980222ac2249c0110ef51226008920481570044055447980221c7a23ac0111cc911a60088e1e88c7004490c4451802226c2225c011230d1126008908e883300448834413802241021e6c0110f210f2e0088b228793004463643c78022) (q (ReplayFast.packedGroup 6 0x2e8c4fa812d0eda3bb440686c0825b220c5408a470e4a0c5427788b313e6173c09647018efe1f4c8b985ff0e02177c41f8139105646f241fcce7133520ae2d585b51d3505669378158904b45cc00b4817a0f247c40be919e82b33e040ac480d8c5a29f20acd173002e1e2448f8921110641e44cc85ef02b21f4c14e415982b2352a34aca8b0d2a293a28bc5170a01200e2ff85a28fdf06c467a445f88be27e422e47cb82fa08723dcc603001d1ed60a685de8e0f0a34034403f807e1caa380c5ff0bb91b8643b871b1106381a356c4131731187e06180ed022d18365468c9514e510b61888700827704ec216459b861e1784356885f1ed60cda2acc5590a290b16162800c8ab707cc7ec455381820e12004c009091e1892286c64b0a121b6a263c4df0052022e04581551d8512ee35582350d3505662f88a5b1492373c1ed842f1116173c0ac449b8b0e38ec014417d8c1a05f224cce3b1f8e1b82249c5ff031738f42ee417da4de1f4c83c849302fa0e9c0c58beb0539124e2d6861e82fb47c48b99025002e1e24490891f17721c2490887c7174617bc14e8b9905ca17dc51a8a5b151a29241b78c2d1ff636341ed84ef01da3ce429c417782fa05dc23885868317079c27d818b06c9121e3bf87d088eb2d0432e4471805236b42ef44178ede175a1dac50d082d0db6573806686b7261c801834e86ab48fc08443518bf2131a196c011222a071a180c1c50b7639da15ec1931fc505660ac83b514910a763da87b9057a17742ef8af7221505ee2b689bd161605ec2ad862284e700644de8b0b00c61452132c1c308e24a2a117cb09211a01f2100c7770c9a192c66f41a1a45e1b441a8419f805217740d08ca8825b09cc1dd40fb80ba2b22045c14f0dda26f40734017840212641b38493033e1e540e2808b20360d6c1be81ef01f641f427d800511de2304452830106d61f7c00b8365021a090c0968f351226071c2a984cb179a18ac7bc8355167e061c2fd859a825b080424c8493033e071480d84290fbe1c6c3e585ef08ea188207dc7df21ea10ac30b408b8402022c27d84990926067c18380fb038e1aac80d829d0c2d03ee100808b09f61264180836d0402005c1b285f101c9022e100801700671a541b240178926126418382010602067c1b3832d0e0e0df424d81c7038a1e543ef901b0b6a0f6400b8553006645042b7856d20fa022c2ff862081170dac31581ef09f600144778b3f10ee10a42c5830d07520434045812d110a206c10e80fb00e61ca411740fb8aee162c08680fb0302003c17087ee81f705d42779037104a03ea096c1ef09f600144778b3f10ee0ea41e38ecb027609bc11786df0e5214542778487104a05d407d9036811715e409e8886806716d480d8795060e3b0c397884b0c0e111404585a5207a43d47a589930e8e099200bc5b520361f7c0e2849b060e1ac4489803324fa0a74761884b1016022c2d2812d002e12ea376c50b0c961b6a019c6b100650cb6180819f0926126424d832c8c93192464d449b8d560c1c80d903f053a274442586070dd90cb6100801108c6080424c832d124a0df21a9d30d07290cb61008011038e1264036849b03de0c04196836d03350cb6319832d11de0d4a3edc73709be415c01485dd03421f6a341c5110c2d18d6685822f0c6a14e2117cd0b0d061a0411788088fd716d47af87ea8fc316d43f547518c7a1f8491c85dc882b16d440584150efe1d423e6cf5f0c8a0a5c36d85110a16137c30b800f20fa01a2019c7430ef6034401947378c8a1cdc3e647f38bde17721a9d13906a61f121cec6db1f92137c03342018402067c24c81c50b760e743ef842915de1f1a3f7c6df1c76361a3f5c80b26151f863a1877b0d7d1f7632a865d0c620a942dc43018932124c0cf87df060208040e285bb1cee489a07fc77f01fe00ec2d344c7898e166a0cfd2af033e07ba3edc00f2106097a196cbb517060cb2066c14f15fe05fc06687d98a1600a23ebc1490bbd0c0618082bd1dc91f3e28885dc8f9b144436d47a38c7a2fea3aec067029e177a38ac1210bb91bee28884178c02177205dc0bb215510062008403215510562da8e4a880b137c2ee435b8fbe105420b8405176615bc89e90b91d320d6a376c77f0b6a169a369c14f0051035e03e8def01ae09ec855449f893e251235fc0e70bbd1a3e7ab836485b70b6c17481468d17143c64140358e8600d2338c4350f19197e32384d70941183e7ba83648b7b1fcc1b2455d8fbe15b42ae90d0814b1f7c05245618d46359224ec04106ee0952225d18125a110ae2b686010c4510360aa86030bbd0e961c1847e86db07bc3ef849306da1ac418381e71a8a185c80d43718d46327a181cf1301cd0b8e895800e84e31ac43ef8307037a2f4c55a41c98852406a0d9c1490a01067e1b681e68273127471340c9910a0ed41d9813b02721afc13882810f9617d4275406d843a0e8c1d486e506d6112c03683a713120df40cf8329036618f474186a31b76155c3a18df1041a0eac1b88b0900fa057404e8ecd09c2428c3f583651f56079c41080f509f602ac02080c9085623b20d9c19f00da0e9c225836b0dca071c0d9830b015619dc1d581c9041a48fc0f38b5906ca16b42bd898e839319dc1de8fab080e102425a8323189906ce1d181c70c66067c372844b00da26241be86ed0dde) (ReplayFast.packedGroup 6 0xb5450f8597101606f408181a8849f1bcc3c389211706151c378842110ce0bd419b82bb0dce247c3848927172a07e41278b612066088c3d485250bc217d4333421f825a1e1c4908bb517720094892812d0f0e24845dc8be116c205b4154891f0e1240cc1b78a2b124e2e5422786e50cf2075453b86e90a56149c16a8aad0d822cec548895114261dfc03887ea83ab04b45dc8bb50faa108419b862d10ce2ca453b8f4f008210b41fe8721103105560b781710671032e065824303aa087c4ce81548703180c3eb4155825a28bc51c895314821e1c490891f01322ed45c187091eba2fa43e28ba30bde1c6c0aa8abd0702384451685df029e1a2487085b90cad087e3558307043d0a462a5803e843f1e1c48f821f025a29043c3892117061eb41ec87ab123e1c245da8a3912a619e43ef88bb0c521db4148862d1e223bb43968b6f0d8225b403384291a3907560658243147204ac380812d133a28bc4a98a410cf21e1c490891f17061c247ae8d4b17d21f14025877f0b5a17bc42785a701d63f841af82d303aa08c2380c0cb0d56090c51c83070e0204b42278953148219e43c38abd1242179c2f48bb517061f7c3d6872b052a0a947538fd5145a28f439688d196de1d9c03388cd8ada22c60e1885a8e571e1c48f870912422ed415d87a7109a0c5421c8d7f1dda0e041184701825a032c3558a410cbb1b94054872d207d032e0968a390f0e247c4908b83176a254c52080cb0cba28bc4ce8f5d17d21f145d180990bde1c6c0aa8abd0f5a47642ef814f11761a2631482911a7201720aac7090cf202a437386f10502241c39582c11dda0554812465d81961e1c48f821f025a290451c878712422e0c3d683d9157a247c3848bb512a619e43ef88bb0eda0a443168f111dda1cb43608439145a1f342068d390df6003c0e1912a843f04b43848a39148219e437280a90dce1cb43e68a2d204a03ce21c8f110e01032e0968a390f0e24845c18bb512a6290433c812b019628bc6a5899d01e63d744fa877f00e22e8c04c87e114620b0436084eb0c5a31a414040cb825a28e450a8787124e2e544908b83176a247c4a98a410cf204ac22780cb157a1eb42f385e9146222c451a85ad0d120a541528ea703ee3fe4150821f0cba28b451e822119b20c94251872d0b2e3d344fe4689919a1e9a065c12d147228543c38a41025602a437386f30de2032c61d812d0dca113c4948bad123e254c520867914620b5451a877f00e21a241f5816902da28b41b987eb13f91a2634488cd914e275a065c12d0dca113c48f8a1512a6290433c87a90bd20cdc518882105aa28d43bf8071114e27f406589d70fd6410a453c041114d22fe16a86931ee922ee0b8865721c20a942a748b185aa2e640fb84390f4d22ae17f800e914f24a45d682bb066e20ec410904919690b56596857117323dd47808f2305aa00fa44fc96f10471e1c5d488928fff07cc23c47e58e5a1f322adc3f703f60f7a168cb471352395c168841a8a5f40cc413438782ba151c69c81df8bfe022c2ef40438f0a249c5748fe71e5624845c18ea917fa132c36385730aea2f343b785e3104e13ac36181df09561ffc1c38042891f3a947f38b831d523c3400288990be2151c5cc8281104e1894297848f2051016e2b9857500b512ae1fc8c3b02de2bc202dc05b0502227c29784ab0ab51d6e0a78d39011504ae095821c82c704b41be83a90826208c1d3412b825a2a14519801714fa258c0b187891242249c48f8ba9176a2e0c5dc8005172a1c247548a47114e28743ad8f0f1a6e0b1c14087e514f216d4024889320662f845b08a5909d603041ec87df038a14f4095912b219d1f960968a33150a005c3c48ba91242001452388a7123e2cb44938b95021a1f9453448a7825a2a144b1882d112629623f2c12d150a28cc5c18ea917722ed44b18a1d0eb63c3c69b82c700020a043f28f2315a522864498a5a912317fc2d34163843a04b400b8a3312c629f45028a85061a29a43c4892117522ed45c18bb9000a224c7548d2d148e29644168a1d0eb63c3c98890a71e9e058a32fc50b0cbd216e201885a91130cdc7a78538910f0d5c521488593fe148c52448758c2e003c0de847e8e4307e43168bb5177207dc32c8cc3066a12a41f289491621154639187c285bf18cc840878b0af215dc4938ae91c7e1a0439089590a8a20242a882de90e310840208867165104b6614812c90b7185c24048438966053241fc4b31c69058e1118162905713bc2f0878c904b001c563481d83e631ba3e7cb631a7505563e785df02aa003a40bc5dd0bbe26148d8480d8ef2041e26b81068b5316a432a46c7861a3bea13cd1ef0d8d0766116827903b118de39c863711651f2e0fd83ed18e11cee47586568cff1cb433f470b9e222162375c70b0f1119fe3bf904483ef18b437581f70cad0096012802100463ee44a944e789ce254a33dca35205e3dd214ec6010e7505f6018845a82b3180c40e412d8f9605f452c8159053a04b48b980170d7205f483c91f1204a19ec00b8b1e8cf71c243e991e3174627d47ee92b306ba13bc116867f0cf627cc1ac47d38e1227d4380ceed0d8104b60968816853b1f4c2ff829c825b41e48f881590efe04b44129173204a1e2448f870923c6269c1ae412d8e0205f48b980170f1229641ba86791242247c38491e31332))) (q (ReplayFast.packedGroup 6 0x142c371404d809a04ac35587df02aa04cc0e4c77f0bfe01c42d6854b1c96224407f861d1d3615bc28b4133860e1aac3c38abd1242247c5da8b830e123e4475487ad0ffa0f6445d88a90ed61db4294847503da01fc110823703920dbc09941c9951a0d743968429012504ce3c38921176a3e4448f8b2d0e123c045998525253a16a2026c12d02561aac09986e50f0e248448f8bb517721c24596836f206607243bf85ff0b5a152c72580ff0b4e3b1c7c1804c839304b453b830d0d5625fc1218679152207241108fe900fe08c40f6884d109e3d3c19a854500ee17e46f641c9825a09140e4835c804b04ac01380cb004a04b45118aa312de1f7c537878b053224845268b8303aa2af43d683d907ee0fe4454888d0a522cec50581c5005a10ac89587b883ab1b943f280a882271e244908b830f5a1eac75488a8819b0c341fe4025804e0094065406f8c3a00b431084d70ade070c25c804d9cea1622012c12b0f0e24845c1804d000a044c3d5878712422e0c7548005176a2ee401287df00de2b5445d83d9115218a428d84a91e1e311c50b872d1f92019c0e1842b019a44ac1c18874822704ac37280a90c8a1cb436d87cd1c76285c2c390250aa501be3c3892117063aa400287fd176a286c5398a4503f23c3c3968d370f9a153c65f404d825a1e1c4908bb51772009448f8927172a113c515912514ee3d3c037811314261aa466c9311009a3fa46d98ead0a7212a41508336822704b43ef81c5005a10ac2f7860316c231fc00783d922562952026ccd9054601340ea406f96c205b45f04027804e044c037812d15464564095853d0b5a152c0548ad48a7b2a242f88ca480df009c08980cb025a2a8c095815500de2a242d6854b153e1e240968aa31242247c5c187090a8e1eac721836f2066179c96185f50aa101be09687df154605542f8878915aa247c1ec8b2d13b601ba089c1130f11118631687df060e2c0c364871b04de14dc779907d0125044e08980270196248448f8ba908c22e0c095853d0b5a152c0548ac512b615ae3fe8a628a971aac725877f0e5a36a42b58649215e202c08185a68a7b2ee45da8679004a1ff4253c48b05aa2282245c89314ad118608980cb004e24845c18ea90a8e247c0028bb9176a00943fe812b0d560c1c3ef81550f561eb42f383d9057611843bf80710b5a122c2f785f50bee169c2928c130582003a245c3070d561f0c3e3871b085240fc3248093160208dc03f44618fbe19e420b8a8d149219143968fc911a1105e59685710be23dd45998f01055600fa0aac6ab0cb9044e01380cb025605540898787025a299c490891f12521c245d6832f152204b43bf89f517722ed435585ad1c962fa42f785f501fe169c50980eb18a6105c1b78525094e0c4c2bc93111d26027445981ed07b608d4955832514a9105e5dc8bb507da105a197c12d1345044e3c380270196044c095423b80d2003a089c30d026604b448f86ab0cf229dc0898a91122e392c7c2411382260b520aac027019604ac0aa812d14ce1aac33c87871242249c4948bb917fa2eb44fa87cb065e0fbc54889170efe29dc5f485ef0b4603fc2d384c1142603ac629823b0a56149c272432f8a5a0cba1f7c91f0ae217c44098666865f04b4495824714ce08ec1f7816b217e11720aac6e5026704b418386ab0fbe40fc3b4871b13a204cc87b4027825a032c0958027154605541978a5f086330c456241f580aa07d41788d830672118418981b1103e031a197c12d089e288c551896f0cf21e1c14c8abd1242249c48f8929149a179c2f48b83172a2eb43d683d907ee29bc21082bb0502219c41d9049057a2a243bf80710662282c0208373065e2ca2198c7df038a44ac3f042bd965a15c445f82bd173105560968aa312de04ac3c38ba902aa224c52f4155825a2a8c05486e514460a6452687871ebe247c0968aa301521ae433c87df14de0b5454485ad00e2202c81a800e81471e1c4908bb517063c3c754854708b220dc19b889917720a640fc8f4f008210b40008385066217843d48f0a804f032c09580a3004e055220bc1fb1eb23aac0608c5d0cb5087e4fa821e804f1e1c490891f176a2e0c0028f91158a1eb43fe83d902c2285c50c8a270e5a19e43ef8a1b05aa287c3bf85ad00e209cc0d491bd0b4e187426b80b30ade009a0d4c7df2506202a0b0cabd0bd21e1c4908bb51f22179c5c18ea905020aec48f8709124e2e5444c8bb903f23f14163876b0d3a40cc5f08525014217d478a4155825a028c0658a2b224a179423a876d0c5a128c1c280c10f0e247c095812d0cf2162453b82d5122d028e06581a9014619e43c3892117522ed45dc802511261e1c48f870914320dbc12740a3825a06a4065897f145644945338787025e248449583af176a2ee444c824702aa028c0968a67217e3f6a0aac0570a5614b429086591f721dac318862f1e16175c41a80a10a71028e096878713ea24ac123892111322ee45da897f02aa08ec1f78f8d101e0cc432c80a302c2059c3b78311082e11742e9848b086a17d415b423b825a27d44bf87d50502087e3498f9308610556096897f02aa17b20d4c6e5019619e4095844f0f0e248448f8bb517062ee43848025043e02a437386f30de200142a3836f0c8a0aec1278a170e5a40cc7af829700ba1b04292823b085214f400786791436) (q (ReplayFast.packedGroup 6 0x5863c3892715d224840a883eb201905465c18ea70c563cac41380c788723d4a04ec08b00860c1c3ef8057004228ec3c38921000a027452780b1881a1d6c76185df0052186430084df1f95027602b80211476022c021812b000a293c0478a0d1706151c7548bb912e61ae42278787123e24a45d68a7105aa2a2c2d6809d01621eac2f38459050220f434e90490c3d02c6378865105024c4434e409d976a25cc634809d066d02b62d68d390386100c0d48754813b25cc18688b3103a1782047c7df13b60c0483e408b80ae02a4095808f0b5a022c3c381511241023e02b80a9004222540458abd0f0e2484493891f176a2e0c5748b2d11722c5487087ad054a22a4795867b018e1ff4546408b80ae00844b98a3b154a1e1c3fe892080b716b42ff802d102d015e09680211482010c095812d155218ac3c3892715d23f9c02d808b025a16b453b8493025a1ae4554862b0f0e247c4938ae91e563f9c384892117722ed402b8b150cb23d3c2959033025a25fc27484ef120a10b40474057825a1ae444c8bb5155218ac4bf81f3206611ec277809d106e178402b84a921c222cc6b180ad0a42195204ec12d03f607cc5da8aa90c5625fc27484ef120a178437b88b313ee10b2045c12d15222aa43158787123e249c5748f2b1fce2ff412191b314ee2f3c2f1808b030d023e83786f681172cb4384825d1a31016e0968aa90f0e249c5748f2b124225fc8b483e30f861f140c984ef00b61e341868d0b0b6d016e68580b0809b06340514043809a023c0ef80210f0e24845c18ea9176a22e44958247123e1c244938ae9000a04ac045809d0086016c50b8a19070e0fc43d98ace80b716b45c18ea9000a2ee45da81f90732290c1c39033159d010e786862b1e563f9c5c18ea902c207e46c885bb1a6e2b3c0218a5b06fe281a021c62b0086016c363416197063aa450f8a1919d630ac41384eb15ae27aa04eca61144a09a4615408b8f0e24845c18ea9176a22e43ef808b013a18ac7868161031a028c3728d39157a2c543d6815d0a9e07cc19586b482c316b43dd40a38fbe3b0c3af87610ada22aa04ec08b0b5a113c3c38921176a22e44938b95144a07e416381610925022e3c38921176a22e44938b95013a18ac0458a1f0086286a045c7871242249c5ca8bb511720274786862b15d23cac3ef844f000a2e0c35c81f918b21b941128a49031a29ac7a7808b03f23aa42a38281057612f443284ff01462ca2112c921176a316437287df1172247c596892715d20014063818d044a022e206808b1d86177c3b0860111550896315811380862912063c62b0ae222cc189848e813b113c5c18ea9000a2ed45128a4f03f23c3c1638161081a3b0c5388f4f1a6e044c15d83370dca2194410842d052e1bb417a8385013a33640634161849e05820efc08f009a00840958953147628543c38921124e2ed47868ae91bfe3f9c0ef8a2d044a28d42d68229145e124c12bc369050209361fa900c845304ac2d6892715d2008451d90c70fbe063434b924b09821c6c575907d0352168c3b98fc9183a22b2112c787142a254c0228a3083bf008451d8787123e285438486ca819b4b34033408f809a008404780a9112a1e1c7e28921129e1ff4513408f8152008451d8a3d142a40bc3c38fd30f86023c4908229044a2ed45c188fb203e24b43d68b030f8a0ec413a404d825a0084554862b14561e1c2f28921124e24ac5da8bb9172a2ba4123824d025a1ae45548a2b224a2cf4295862b1e563f9c3728a41009a29540668a6704ae33ac4fa81df1521095e27489050dee0fb41788cf51eb207d408a8256819b04b45208a2b1552449459e852b0d7201344bf844f01990136096897f009a36943ea424d825a2aa4315916915750726110807e81970c3c5af404d87ca3a22013c12d14ed009638484390fce1f1a010c027004a00840968aa322b2032c3c48ad512421b940548005009a2932010c021004a009c12681c8854347c414cc78909ce24845d48005110d0936355812b0196093420689d10532191402682311a721b4c28881211caa003c8a390de853302a43c48ad509ce24841f8856a849b04ac06591d923e240945b485dd1c76438a118c5ad0a9507260658027004a04ac3c38921123e1c240c5812d14ce19e454881c919d642fc316836f0d81016609690bf235900c60968a6712fe29548ea830f07b61a144918ba3028206fc3d9845d0592215443182f300aa01647988df5006107260968a6703922a42010c12d004a009c06580211546297c218812d154602a43728a23009a0a645264021804a009c0958021031717fc097c5ad0315047e08f89a48043032c09780210f0e2af44908bb517063e445628ea90f5a093450c40218dca02a437986f1009a47648128c3b1a0212ac010854e825f04b409580cb145644945338a910f0e04bc49082310bca3ab423a876d25560f642518385009a030469c8589029e09160bf86130bbd08c60968a670f0e247c38480cb025e2484372804d2556072685f830d17d2476c616404d8e5a1cdc3768f5f052e1ee435f4025804e032c012804d0d5604ac3ef81c9025a2a8c0aa87df16b60c1c355896f15121e2456a8ef11242247c1ec83f7149a2e0c3848ee50f56282c7fe88a901ea10a428d8361081a12041108d6503864c1c03f404d804a009c02680ca8267) (ReplayFast.packedGroup 6 0x229437886f30dca0c1c1b5911509961c6c34391410ace01a45e8865309c901a613a81ef09f60f9c18783a90a9e38340b28869110220648b083c70ae615d40e9843d08f10006000812b004207bc1d4819b04ea0e8c3fe885300da156c234844f035201c43bf806f011613ec03483ab03f2499c1b583df11d20f641fc8939066233040f385e710e101a609580710042022c27d861700de1dfc0f783a9033609d43fe88770ab616b404781e706d60c346ec8f11087e01a41fc80c512d101a635581e900d223f4230408b8efe04ac2d6802103de09d40458ffe80df1dfc3ef812b0b5a17fc401806f112106a60f783a904ea0e8c3fe88ef00da071c02d80111cae26a47958b471fce32042fb85b109de217418684391a160b2c2f08278811700944984001800204ac2d6802103de066c3ef842503f613ec056808b00e208c4322872d084d022e0cd81fb04ea156c0e3862b061a17f404587ab1da224dc2bc857711ce21e447886571e223cac3ff408b89f61ae413a83a90bce17a40d4808b03cd07ee35c827507520f9c0fd83df038e07e411883aa83531f7c180802d20fa06a20fdc62b061e00141f38fff11de0f7c49b89311e563f9c0fd81f311ce206c440842121c210d2000c12b0b5a00840f7819b04ea0ea437287df084a000403882310c8a1cb41d583c109f6109e7af827300ba202c1ca806108ee18821e0c1f9000a2f4421c88530bd21f1c3e28ba300aa17dc6e88524800304ac01082750336109437886f30d7207bc1d481c70c56109c1e0830d0bfa10b449b886d10f223c440d8f2b0af215dc78884eb08f20a040f98f51000110b63ef83af038e1ae40cd82750752151c3d783d903521e84045c2810bfa0c343158431011621dc477842c878307bc13a83a909f60f041878bd1126e24c40f9881b110210d62bb859a884f066c0e3862b04ea1bc437986b9089e0ea43d485e900aa0a0421384fb061a17f442383ab011e079c218808b0b8a21dc5ec8f070a4910c63b8881510fe2ba4216cf071e5613aa213c62b000a23bc7958fe708723d4c29244258fbe16b402d85ff00ae18843bf85df1f3e169a210c30f1da217842a1904a84bf0a2c12f850b1d810cee3498d3f09d507260e48d7e80d3239c63486570caa0cdc0f984a50bc210b440d40618c8a1dfc03086a10b0a165c857861700d104b6096833a883f04b426a4419825a245a1fec12d23650fde09686a487db04b485f43e5825a37321f1c12d08490f1609691ac876304b48cb4399825a493a157c12d055d0e1e09691e6870b04b420c437d825a45a21b7c12d23050d5e09683c4865704b44a842f5825a4752178c12d1d8d0b1e096897e854704b45564275825a0df2134c12d14cd09760968a40849f04b45094229825a2a12112c12d155107960968a9083bf04b420f41d1825a109a0b4c12d0e31044e0968aa2814304b4515409d825a295202bc09d0eb6185c289805680ab1bcc58d4043970630ac562852d000a22645dc891f12562ea4596824706ae379c6758fdd0a4a13ac45788bd118e20e437a805519ea0a9c2f581b12622167a010c12d00862a8c51c8021113e297a010c043022602845448021153a1e1c48f8b2d02bf3d5c53740a1825a044c0218aa3004202848918895153e02a4053c7870f862af449085c703c90286096811300862a8c0108a9d147225bc09587871242249c48f8ba917062ee40028ae90e12151c5268e8b14de05a42fb8b5b0bfa1ce429284ef108a07642bc88b309e64b0c2f3815f0f56028405383350cfa41740e841d982ea18d43e0835c82d31f7c53780ad0f0e249c5ca8a9d0f861f1c38d8429027e0bb417f83071016288c016822b13ce282a09fc7df03bd044e0218021147204ac02d812d15461e1c4908927000a2ba4526912f021f1d6c04e86830051016e3ef805a813b01d43ad907d07a21f64193408b861a18ac19b84210bc221840f981d880eb1bf426340578a221402021c0570086008404580750f0e24845da88b90f0e2484121809d00ee28bc00287fd1486298c058c40d0eb6177c01485ef0c02142c3e3800f064e181203bc787124e2ba47f389211e1a18ac5da8b8302da24ac12380771e8610dc04c874908bd01de3158f2b1fce2b3c03b83f510ce19a461d409d8f0e247c4938ae90c563cac7f389211e1a2ed45c1816d0e12095c1128a2e80eb022c02b8b4f004228ec530897317063aa45628c2b0de201d42a7816f100d01d60108a3b14c204ac04e8a8b0b5a2e0c7548973158a1bc42a38459106e012c485833705762ee41f88f8d0f32001444c8bb50f0e0e644958ba903e6091c1ab85e10f6610d44598d93062610b42fa8074813b2e0c1f887990f12105c48f40758f8601d409f89b709ee1762045c09d0116010c18387df00ae0084095878712422ed445c816900b6043c00280b10c56044c524410f8c561e1c490892715d23cac7f38bfd1e1a28c451a84cb19ca178c27588b50ad213942528661021d05a6315878712422ed45c1816d123e249c5748f2b0e1205a4112c5470a5d077e8a083950ade0a2c83e8b7882d305843c3891f0c56249c5748f2b12522eb45968921146228b47ab808f146a27f40b48187104d05b637987ad054a195a0b4c0ad0b5a1f7c0ae85e918760f640b681690352045c07585a70b4a1dcc4c291b91159061e2fb84410f8d))))) (q (q (q (ReplayFast.packedGroup 6 0x24844938b8317722ba45628c2b1c8633ac296854f02de0ccc188831305a1097e0fc825f04f325cc112882314c1097e2c581f303f2097c134837d054618cc01387c3168a13247ee82cf1cad097e0f981f901a2162c52c92c7226e0fc453487870f86249c4958ae9048e2cfc7ee87b30f1907ce0f980010c7e1be437d8eeb04b71034007404380862482122c75b0bfe177a0fcc0d114fe00040f9815503f2034411dca1d0dd62a020aac63f0df21bec30b8155081a3b0a0f9c0d103e6087210bcac71e2234bc42c41f381a207c608f8a3283bf3f6c4e341799062291a0acca43138a285a09bc7891242249c0028ae91f65047e3c381631241034600080d1023e0e9c0ac813700222fc20acc275079a0e9c000836b038e07bc1d484fb03be0c3c2178005100a223c45280c11e4e1ecc34285830592216400885bb099607c40ac411f81a200040bc811f026e0774308900f0bde3b3c2ef883f0d7d050e54589a9151904de08f840d0c7e1be476181dd0dda3b0208fc5ad1d9a17fc0be81370bba050c05d89852476047c2d2417d8b5a17fc40b417981a2000432781790f1224844958b831106091c0f9895304ba28bc5168a3523b2480c3d68ceb085e3c94296809902f907ce4958247124e2ff44908bb9047607cc35c821684770894134802703ca027417a803107fa10ec67581bf1bce311412586c2842f24845dc8b31000a290c5278043149107ee04d879d1d9d07c6358863f0df238943ce8743096a16fc06a814d048a160a0bcc0d1000216b476685ff204a47c409b81430f3a05e451d91a3142905e614c835682872f740bc8754826f16b42ff8ecf102d0346000805b0fbe050c09b84fb04ea07bc0e3836b06ca00142658877114a23bc0f88b4707461be437d80d102b31be431f83ab06d6079c70d84a30b0e19d470a893502b2177a0f8c7df03e20e8c73d91770bde1e8209bc0010286016c09b8225013a0ff43c58927123e2ba43848b47054607c436580a08287043c0fc81fa826f016c00081370f1207ec0a18953147628d451880451429050e3c4814303e507ee3ef805b081a07ec00782ff1162185c5ee81dd201e3b3c1c1848308fa100483e861b0c2612d429d85070d7d07ee2b686011b1617745ee85030ab9050e3ef810f0df21bec0a180d18b7600b476985830c06096c06841438f1224844938005172a2ff45278a451492285c4ff8de70996178c0208142826f016c00081f10f1207e40f9813683f30c1c05287df20fa1e445ee81c30856216a0f9c921124e00145748a4f148a2924921885714a107c635880a50c7e07c41c085be83e31be405141e98efa3f4414041c989b21ada0d4c5cd126a36e20b4c3ed0709058e1148005148d05563ad87930dba1b6c1ce86ed05161444201823a826f28ec5168d8f147902fe37c863f0f8602fc3e3412b83ba008207bc22504d2313c15140bfa4f210a438d8fc900ba085c3888c4d064e100c1e840b987ca02fa010c6b10df215043a18326800300040108275079a0e9c0f7819b075204ac05c86790826058c18686b3100e1a7c1d5881111ce21e435581f3013e03dc03683a308d219543fe87c9111e123416240f7875209d440380c10d660884480877f21460d94072c7f103cd02e60108001074e07bc0cd82750752071c31580b906ca104c186821b0d3e15cc43c88f1099e1fa2062cfc90e8902e601081ef000204ac1d3809384ea0ea42d681f081170714180907d00ce160405c891a810f0f4c70a8ecc80df021c397839480bf0c34355830704ea001421c887706ba0d7c56f822101d6079c03f85bb06023b947a58c0880030084000836500be00840f783a9033609d41d187fd10ee01b42ad846900de17c42b88b991eea0aac38d80110e4631fc27d808b075607e493383df1bae238c1fc83110626225c27a862480df00840f783a9033609d41d187fd11de21dc429806d0ab611a422786cf00de13ec20689d101160eac0fc926707be238c47488f912723304454851f0d8a1b243928723199233b42b985750f4a399c23c408b8fbe00840f7812b011e0c1c3558f3503ce14dc0b4890f20fa0ac42148ef3012501be0f78275061e3ffc49b89310b1e206a02fc00100bd01a6322840d0df6321c007861721be097a02fc6b900420d9422781ef033609d409580690cf201bc2f8808b18fe13ec06283ab06d603942f384a900bd03962b88cc9061a09d40fc83df07f2156c1d482bb0502219434e80f701ca238c42888691b662ca419a84a30082030478481e681cb15c42f88b2d1eea0aac67682910b39031639687df060e1aac79a8767119a34e2045c72d0c8a19e435c8365033609d43728155075607e436d8e3b061a161c060841717ad01be01081ef033609d408784fb000a0f9c43b806f07be07b40fc83ab0d560722037c72d0c8a066c13a86e502aa1b741d5826f12aa10e443488811d9501a60108365033607bc35c81c700d2022c27d806f021d022e13a855b0c560ea4187800507ce3ffc47783df126e24c42678fe703e6239c40d88810caa15cc2ba836b095214e442f8137059901a601081c706ca01a4037c5f100420392034c02104ea066c37886f30c5607bc08784fb061e001447784cf1fce01bc1d581f912aa10e45e888690f8e01a440c858d0d0d01be010819b04ea07bc08784fb000a23bc7f3862b099e) (q (ReplayFast.packedGroup 6 0x2f74033821105cd06fe18386b1014a1f7c00781d10ada351c6c541798fbe16ec04781c50602012483e808b22561c3c1828353001d00c600280310c0e04840008271037a1f7c311813f888a06f43ef856f027b41f41d241218c0e06f43ef8b8e80630014065812114fe1e244938b95000220b43ef803102721be403782ed14d228748aa849d140904e676187df001e185c17f88b117ba04fa090c7df0b6a071427e82ff1cee09da065c001019616b420087df181e160c007861705fe049409c40cb8b5a10043ef808f181e15ec2c18617064e38541e84031905a08ea002c013019609d41d481ef038e13ec187800507ce21dc4478031074e1a1421788110e52116c797836910c611241794031819613ec13a81ef000a23040e3803100260dac347821d01b7181c0de87df01b5032e0bc80310302004c0df8121058e0974112826905ea0c3c3c389211772220c39c8c4501960ec421d8e8b039a04f415b4121837e05e400980010c9e076c4a981211475076e41881bf82f20274516895714861e1c5d491f10d3d05e60188013037e28cc51d81bd0fbe28c409d8179146906fe0188013037e076c418822883b706f43ef8831044a009c09d81e5083214720e8cbdd0d6216fc31f9132837f291c0de87df01a205e630380db8b5a1882018c013006209d41d481ef09f60c3c06d83a7085e08745cc880502c60d9206dc21d002607bc1b58275000a23040e3868f0fbe000400981ef0b5a09d41f3830f038e3b342bf857b181e030425a85150666036c437886910da0e8c036801111fe24dc319888b0d8a172c3d8413787061212018c013006204dc51d8a31125e28d209bc137028f08940f280270277324c7ab4137906203465278a49125e2912018c0130002193c01880d112a6097451d8a2d024328bc21787871f9a248449580990bce2e0c12381df13d10346018801301a20b1c1128269013a0bd418787871242220c1cc813b1d1610ec49185cf027a18dc27740d1806205e48ec80131d9a030481291f1066638b44348873110226642e485c522761dc452789570ba2290a018c01300021f7c0188a2d146616b42bf857b181e12d428a80db234100c60098001006202741148225004e0c3c16387df0b5a3b342bf857b181e030425a8515001e036c17f837d05460344023824f1872248449382df17722ba4050833513521ac495a40d1844a07ec34680a08063004c0bc87df000216b4766857f0af6303c06084b5001e1454160803101b6034418783e715e103464ff8c391242249c5c18ae90a8e034206dc00f0c7e1be490040d192ae293c9218a510c66098c05340318b5a1f7c04d81c5017607ec7678627247609ec3a386df026d004e00080d1002609d41d481ef01b600c40df81db01cb0d9407283a681b70344009827503de13ec002887701b6079c090917706c9048613a81ef09f6001443b877f024216b410e412195ca224206dc01301a2000406d821c802700040688013081a076c02389d1037e00c4351863d0416003c0e8839f04b606a41488147029e1b4c0bb81210eea232a148c5df0bba053c973425b846e4ada105c6a30c7a15b4300820b0bbe3a0c0a7895f00cd076e20680db04b607464e8863d0d46003c0ed81bf0062082c0a3814f0da6048472a87750d36451c0f083d6828f1a8c31e8bdd028e0b6c16e82f905ae1dd40e883ce84b71a8c300820b8c7a177c2ee814f0895076e01886a303b6003c11b86a7193e2f7472a86d283b7180435187510bbe053c5ee41bf881a1f7c35189d103b6070c0df41db8fbe1a8c4e88145037f2f743af87610ade414a0a2c7df080610ac1714139870611f2018c6a30c7a1dfc5fd8031123a1034351863d0d5e0512018c6a30c7a2fec3bf8f9b04b5004e068801312a609745168031027228bc8ec842f0f122b54490892b01322e0c12392031fb60506296854e827328d4516813913fa030e0618788827300041588a3280630004351863d0b1600b44fe8789123e1c24516902508723bb446a401381a219e4000801303b604e4163826903ca027417a803107b6248c3428ceb061e2e8c0a081bf08ba0bbc2ea86c10416093c3c48921177218e46618e930f7d082e11480db9d0616ec04d85831b763b3c06d820a83b70344009813904d2027401883db061e090c680822902c70304766413981a2004c150402d8efe16d41494013800207cc1488013013a08a40f287df00021a8c31e8e83005a093c0b18801014216fc0e19177085621f442081390bde180c68c89d1001e13048b241398fbe3a0c31e85bf038610ac18386a302ee177c2ee8481029204e48a34163800200b412781e50187247c3849176805b1f7c35181c5005a026c7698ecf0856180c6dd84db03b6327a009cb4f02c62d3c00082b1052207cc5dc8005166229145288a490f12247c3848b2d204a18e414c8a1713fe46741a88baf0186004a158c7df0d4600b404d86031ac90a6648f8a4919da2cb43848a4503e6294474187df0d4618f418385bf03f605740e189ff233a243c1b0835104420cec68b877d097d0a4e6fe803b11210a4600086a30fbe047c2ff877f005a16b47668e4b1122188405981c3201107ce35185cd0df249f414940d181a207cc10e425f8c6641fc0fcc8fb09e21b120f9c0d1146603440fc81f304be29fc114896314b229e4540878907e2) (ReplayFast.packedGroup 6 0x1a8c2dd8fbb03822f74033923b1d9d010e01091f1000a004c3e385f106ca079452488311469008600180011d061f7c01081bd0086017c13884450279017e000801300060014010804300be021c000801300060014010804300be0e0c3c4891f0e1201fc042871b011502160de8083010a1f7c74186a3011e024c3728ad507b2121423f8757034e362a049c6a30e8636ec26d86ba811f2f74066405f8002000c0028021008606043ef8e830c7a16fc0ae808f00be07ba047c0050f12247c384807f12422e0c27390250002000c0f987df0026022c38d8f350dca2b541ec81d704661a4c21481e905ca2b7c2338a4881173dd482a40439d0618f42dd803318f216fa019c5bb0d46012404d833d0e8648ec07e40218fbe00040018e83000a1a8c31e8021008600cc83e847317ba070c8958137001e1d5c6c585ef0abe41ac1b8877503c22e741e74033808600040018021070600ca043c3ab03ce13ec09183648067001400180130002021c3c4803309f5021e3ef86a31242247c5c1870900fe35943728bdd0f5a070c1ec847f1822121203fc32b0789010e0008003000a004c01089d10fbe3a0c351863d060e16fc79a876703861b942b6800f0b8622c411b8755204a327c03f8615098207b42c380c10086021a02fc4fb00be0d92043c4ed0259010e490891f17722cb46138d25146900864e887df0d460cf404d92cc800b00040018021043a0004001800500421e245d48229017e28ca018c6a30d161d8a010c6a30efe18f42d68e4b0042181c2d3819702062fd43aa8dba80433484351877f0f4643c42d68e4b016e3b32002c0010006001410e8013000600040028a330002008430381bd01061f7c35187a3006209c4090891d035214641c18875080641f42b78ed917ba14ea018c001000a047a010c0050fbe1a8c3d1877f0c7a003c57d90f126523e6c2878d84800b1f7c35187a30efe18f474180db13a2003c57e869905fe3e6c16c809b07060f8a001c013000607bc0e38005074e00841d483a704ea07bc1b2857104350086049821c800b000c10e8013000600841b28571038e0014000836b0062079c04382710085021e1b581c706ca00c40f38571014a010e18483aa8063023c0bc804901150086001821d000200142d6840101b61f7c7668c0f0afe003c30b84b505fe04944588961010d000e0098001006200840a38003019628ea001c0af07e2000c4b98a8b14e21e2461e8ad5123e17a420b82bd0ef9000e057864f07e21e2461e8ad51242249c494892b175202cc2f385e917722ff45d6824700063a2c7ee83691276226c45a8281008615a41538cf5022a29aa059c3f1124224ac5c18bb9048e151c6158ac50e8227d47ee83690bce20e43f78280815f298452d813b14ad00860108a33004200c40e68228804300c400280010b5a008451d899d1cae1f1451e871b0c7e1be414b8fc901a900860188279015e16b40188013004205a41cd878712422ea45dc8e8b01660fc43a0889281671e1c48f8709124e2e54024818114ae286446d822b0bfa1e947f5849d01d645445004021815e16b43038181010a00c40028013000207ec0108269004e0fb41278c391242249c48f87c715d21c242fa8fdd03a213ba010c0010d6200841f88ad50dca15ec2c1879d093e02cc2d240af8062001405c8a330002061405740b9806209e405c8031000a004c000816903be1e1c490892712522e0c5dc8bfd175a151c74581f5129628740958a5914d2107c1f88fdd13ea12442f390670a4a131431d41f58f0e24845dc8ba9030a07641f88fdd0e8224ec93a869e830b16b437c8ec3030a0a5c06acecd215606d406a41df821a04ac2da80bb052a06140ec83f10f0e30ec49085e717721d040edcfdd04ad076650c86eb14c5061631f8ec31f9102e60188279006200140098001017209a401387871242249c48f8ae90e123a2c7ee89f509de061412781d184d227d474582c707da1e5c3e3830d01da1ce40ec418583f608a205cc0010c9e074405c87891242249c494892b17062ee45fe8bad048e3a2c4a58a0514b229a420f837f07e22b147ee85e709d6095c44d88b5056a0a9c2b481158672045425640b983a200042d6802107e21ac456a86e50af6160c2bf877b199e035425a90ed0b7d008600086b112b6280452b8c39061a2484493891f125212ac39c8ae90e122eb474585fd206613bc23d883d030a187c31a817503b21c6c7f5835d0bb6274c07584290c7e1be4010805d0e861dd405c41d1800207ec0e6cc2f017d04ae52c8963143a0fc44e28c3b124224ac2f38bb9048e3f744fa81f504ad02fe52c8963112500c60028013006228ec05f80cb946a04ec51840bf817e036c51940bf819628ca018c005002600c40958789123e2cb405f81bf94fe29e409ccf5714d102fe0a3800104e21e244908b830a8e24a45d6891f165a249c57480490116252c05f8138827f0af40f440bf84e206f43ef80bf027e3102045c1bd0fbe0c044f1808a825700c4002812b14fe1e2441684e714f229a40228a1c8257004c0188147000a0004052800102f21e244908927123e24a45c18ae9165a2eb42a3894b025604e609c8a8b14e22a9415e8e4303d104e63898cb1151a17c4306412b8c7e1be476180bf02721b6c2f785050ab902963ef80a502560c1c83e81cd038609dc0df41cd814a))) (q (ReplayFast.packedGroup 6 0x161c2598b0922fa19943bc408f80021f7c06a84b50966023c58480e081ab0004191800117ba19d42c3833f0ef1010e0008007012202dc3c3891f0e12077406680010fbe010c06b8bdd00c200647d3820d0c862c2425a8c4d1626427418282bf04f603542b6800f0c0640d206ac7df1ce60a7430e40618002035c06a8bdd00c2161c1a080e280c3000425a84b30cd60182071c0010cea161c4a3807d0ade141c74840d78002070c20880df02fe161c190884281ab00045ee8df10e861ddc3218341131e161c3328b128087000431f89910df627ec26e8042816f000405b8787123e1c240038091019b29fc8bc90008197000437c87df213a019c10a83051b7e0bdc8ab9181096e125c4058fb122fa1dd44da85ab18263b0a05cc787018e162c08680b8817f038c2ef40b9923e1c244908439104902de0038083800216b46f790ab00ca103c10a87df17ba0c1438882bf161232f48be80d70682202c5878c0f0be62692030cb0900fa45f2003c0070106018404e826912461a1401085ef0e360df411480938002177428584df02b63dfc37f90031b9201f2030c08300c22a7452f8a4d12de4724043c7871f9a248449580af1706091c4f48e571fb614b445140618106001c0308973149e29849048a8b0f0e3f3449080af17063a9c4f48b990de2153a030c083000e18ac3c38921124e24ac5da8b8315d2091c45c816d1fce018452381610126005c56780af14b1018600080830f0e247c315892715d23cac7f38921176a2e0c0b688b91256091c4948bad1e1a220c003806102c2021c3738093002e1494567885d07d630ec0b7816502d648fc0578a01022e03bc05b876f0b220b341dc81d3179902de59688830c5622cc18d902b08360edc34087c10b2902be21780988127296c1f0842f0f662162030c00101061e1c315892715d23cac7f38921176a2e0c0b688b91256091c4948bad1e1a001c5248a4300c233ac2778acf113a0fd461d816f13d605ac91f89ff023a0dcc12582490cb213340a94083800e020c112809d0226079431583150f0e248448f858f1165020e000800701062a745268a89062a10e48d18a23060e1f7c0618a0b0b663b9484e8c7f0ade17bc1e54083800e020c34a808301261e1c4908bb5117205845234083812629fc049862b0f0e2484493891f176a2e0c4418ae9117205b47958083148d024e00380930d2a000400380930f0e248448f8bb5165a22e40b08a490b6617c463e89fe81270004003923f0126293c54580c31419024e31587871242249c48f8bb51706220c57488b902da3cac0498083814a005c41383eb01061eba049c001247e001c4ff919d14922cb43848a45253e1d6426584c30f8206ec3f440858002137c36883dd0699001e049858b010a2a74526896f0f0e248448f8709000e029621c83150e12085a042c08514fe02142c587871242249c48f8bb515d21c2445c8fe7014a058405740b380021f7c18389ef1e3a025a057d179062a1c2a052c085148d026e2ff87df038a2e3a04bc6e501523b0c3b240878f0e24845da862b170605b455e88a90f5902160428087044a0274050832b2311021e042878712422ed445c891f0e12220c5c1858b012e2664052809b000e021c8a683e10b9233c2052c9990bde04ba04bc0850f0e24845da88b9123e1c242c5818b012e031c0038a2523fa275c18a8ac71afe32ac2fa8eed007e088c07685251b1a151204bc0010316113c4938ae9172a24845da8a4f142e293404b85b31fce3a2c1158dff030227fc3d2849d1489026e4908bb51172249c5748a4f142e29345218f0d1fce37fc12b40978002249c57485ad1bde293c50b8cb114a234e40264085810a024e11281130c560274163858b0f0e2484493891f15d21c2421d8f2b062a31fc6bf8f11116608b441540538002083c102836c805f000418385b3072216b4130819100a615bc0178ae3037a303c8a0901920d1021e4ad8a6102c2297a042c78712422ed445c891f0e122e0c2d680850316162c0038a9d010e0c5421c83e10f321f4a003c0c702c23a2c8ff8315087235fc003873902ad021e00085ad1bde29848fe83910fbe00942f788ad0eea4282042c0010486293c4ab8a4d00ee290c2d9857f00021e1c4908bb5060e0e4431584a3203e196437280a903da41a471d8221197a025c7e9408382ca33c203fc0010722080403f877519a2020426f922e80ff00041c88201060e1de44c88b090f06142c91784d320d10186527895700ee293202fc329000101662ff84050eb901162f781f8806f018414580368087142c6b840178bf63662000c017000100ce0a8801387d63d52004caa512ee2a345398a27008a1e2a002c32f03c9000e53c8c9714b1000601983af000200140018679002608744358a790f12139c2f88921123e22645968b33082e3c045cc82ab1e8e349400481c90a4900ce00081f10439008617a8b9903c90006002800100061a8c31e867900263a0c010804300be0e6c019805902ba2f745878067070e01fc3a182ad01060c9c743407f93a23a0c351863d17ba2c3c033874324760acc4af832719d215b48a383a080670124019405f804200040018e83000a18f433c80130b7e05740fd805989ce016413a80e503dd016627391451242247c5d48b830e12352c02c848b094e390c0f4821f057a296a019c0331d06) (q (ReplayFast.packedGroup 6 0x37c1908561038600d2021c0011d06427435180e300ce037c1908060807f1a8c071872d0b9a36e47128ddb1eee19fc71b869a8037160c2bf80c1094626545378a2306e6282a00bc03f002e006c5a7802d81522e0c06b401b81e6006c00b803f0152001c33c8787157a248448f85e9176a2e0c68687ad19c200b44f483e914ae04fc52d402d9486087c1f981e88037005c01f80a90f122b544908ce1176a2e0c3db8d0d012a108a00bc043089e00fc05480070cf2006c3c38921123e2ed45c18d0d002e1eb41f583e9005a02bc2f380c714d229e445f8280815f010c016803f015e1e1c4908bb5089e2e0c00b80a90f5a0f64686891f0e12012405a80bd80021f7c1c981ff038a0bfc182842b08fe003c0d1860302520f2c06c925e805b00fc22780af0f0e24845c18bb5002e02a468680070086006c01680bd017e281205ec03f089e1e1c4908b83176a005c2c580cc81731f7c3bf891d262e15bc2998623037a3592016c001072602f405c802d0bfe2d0a057c001000e1aac1c8803f01522b541ec87df0f2a09640c88047037a44f417d40438086113c01f80a9000e19e43c38abd1242247c2f485e7176a2e0c3848d0d002e1eb41f4828101e6031c05780ea81e70004003848721a616b4766898f020e1f3a021c043007e02a43c58921176a343448f87091706113c56a801707b203cc05ac03f01522af4003867901d6033405a89ce81e7000406e90592252161c71d819e808700042d98042819b1e1c052891e816b1e1c4908bb5012b18b445d4017815234343db87ad02e22944526862d21c2005a021c001008e001c1c886ab060e439c136822103da1e24490891f176a1c2401f8d7f14a23f54526403f819a025401f86b923e22c7c00386790e122e640758a48807f0254066878712422e0c05a8a47008624ac12386b9000e19e48d280c714b21ea4910842f1246116c2a682c9007d02d600080070e5a08c42d68def1a7202d2066c0cd000e025435c867901e61e2c48f810394d20b5453c40f38002033404a86b90f0e247c2d980ef965a1c24003867901d62212066c0cd01dd02fe02f8921170617a42f38a69148e29f405f8a1c819b00040668ebf1a710336003800104621cb432285ad00e23b342bf8e3b0dbe07847b785971cb601f429a8e51210502fe75388a6816b00043bf8645090e1b744fd81e10b2d018e0008b090a16018c208819e812b000407981030f0e248408a80071706033405a86e50f5a111c8f883d90dfe220c08e83ad23d202542f780be823b000469c86fb038203640bf8135023a00642858dc3160e0d3c137830b0776291a08ecd390292003c39684db029a08e417587530d3502d600380f302061cb432287370dba3fcc05a85df01e63ba205ac0010dda2c2436d84df0dba045c03382af050602d41a740cd8002001c08a872d0c8a1dfc06692ad0cbe34aa066c001019a001a08bc6ed029247ac0a6411581e6001c3968ee90125040e00080f3000e1cb432286ab01d2040c4cc85ef0e2a03f43728d3915aa0f642ef8daf02e608fc3aa40fd8e5a191439b86db0dda395425d8bf3046e03f400741038d561cb4322877f09f2158c7cd8649215e182407ec60b0bbd03a6000872d01d234e437f80df0b0e3e0c33184971bb62fca074c00101d21cb432286db0dba1bb472a8b0909762fcc03e823723e6376a079c00701da03be35c878b123e1c24003867901d6291a076c0010e5a03b407286fd1a721bfc84e80df0df6161c3ef8f7f0386198c00c828f18ee0efa072c0010c8a039436e86ed1fe62c248be80df057201f2076c0010e5a00f481140cd8c8a0332075c31501e503a6000877f0e5a19144c889fb0b2e158c28586ab03c22c1a072c64500ca1f6a071c0010c7a4a92070c78912422e0c47040d7a5c2296205bc603036502be349808a811f1f7c0de860308a1021e86d8000808727a452c401780be29340b687a6800f000400b804304d2001c1ab84d106fa2fc200bc017008647c40438a4f14c20c541f08973011e2a943c48c3b15aa119c5d485e70191023e35c87d3163d021e02191f1002e001c05780b7011e000432784d10f0e021c493894f172a2d7205bc0af12ea00044ab80af008647c400b800709a2056450b8a45123e468c4f6829f0eda1dbc18b831906b21ca44fa8808815f000402191f1000e290c18a91a3143213448b6408f8f1210bc490892b015e2e0c12389e9172e3a2c72b80c708763f6c29692c4802f005c53f808f016e077402180072666035600086f90c7e03363768d2a816f162c05b804323e2001c31f86f90bfe162c8f1899917461c6c39486ed0dba1b6c3c684df0a220604007908304fe1ed4033408f802e010c003864f011e1c7491040b78086001c3278787124e2ba491a808f0c6626a472b8f2b031d023e8e98a5114c625dc04340178002010c91f800702fa1e2448f8709002e13448f880e923c6395c89f92430186283a00bc0430f1224a45d6894b1256091c4908b83000e193c00b8a4f14c24824512914d13d202bc4e68140802f1e244948bad1296249c5fe808f087602dc52d8a191402295c6f380170996124205bc42f010d023e5218a1713fe29145248ceb1fba01042658de70d85018e000850b0341010e00080b7000e024402180630f12247c38480cc80c7000400381dd01161c6c047806301be) (ReplayFast.packedGroup 6 0x18fc77582c31ae5022604480a50451022600080a5003a02cc60f87871256091c4938ae912422e0c0038089018630ec55e87b707b21b9415480c70c8a1cb402e8ba10852372c5cc8a790efe1faa063ca7d176a22e400e8a59016b29fc4fa80b48187007408685e914b2179c4b18a7d1eba27d422c828108662fa441e87c503620d0a044c01d183e1e1c4908b83000e030c00e8c1f0f0e24845c18bb5000e02c405480890f59008652c85e712c6287453e802114fe4a340ed40c381621eda05fcd0d194a025446e40b587ea2b3a059c001016a02cc000923f048602fc00086ab247e007452c843317d22e642f78a790b6a03fa05fc78512422ed400e80b79172296453e8a7f06ea01da059c001016602d691f82288167000400380b1015248fc04eceef0f0a24845da8b830f6e02266868a7d1bca22ea00ec001000e0224205839307fe01240e287df03fe44ac23f8429088a13f400e809c81130004003839307fe1e52039c731000100b60008eef13b21f8a010c0b514b1004e50e838f1409001e000800706ce00840398c1f021247c40098b9b0aae323c3ba8b0917ba125c0e080f90f8e17bc7ad40138002001c039802123e2022460f8109016e1aac052836700261e143e389210bde2e0c01680fd0c8a1b9469c87ad01b20f643968dc50e2902260038c1f02121aac2da89990bde03fa039c0010042001c1b380730112340c2d981c501661a8c0718fa9017e1ccc4e880c30ade1c3464183cb096206940679252818700040e2907b00ce212c06c9252817f1a8c3ef80bf0ade1c343af40bf80021a8c7d480e320f63bf48648775208902ce0008073000e022468185b3038a1f7c02480bf06ce004c0594089800201cc010800706ce1aac18387df0112011c4f787670ed22744047803d037a08fc73b408980021f7c18386ab0b66406c3ca909d0ade14dc4e881a7079501ce000800706ce022468180490fbe07142da8072817f0de405040898002008400383670d560c1c04487df008e27bc12d876710163c744e84089800e0d9c044403b8efe040401d8dab13a225f2009c0210cf2291c3c28921123e2e0c4b1801314f229a453e8103057a3a9c0f440bd81420e3c1274021800e008405e800706ea296205ec355000102de1ba8268816b0e2c50e402f94160e3452f4021800e00bc010803386f6093a010c001004200be0008007005e00cc05a80b71a0502e620b8a8a816f16cc3c2891f165a06fa05ac001006600bc3ef800706ce340c0e28049016702747c481eb0905027600085b305fe022c05e911f0795022e30087b88067000401780070122022c04e80d3232603443c28921124e2ed45c18ae9117200ca04ec001011600bc2d9901b08520072047c001213a098412c913d05d217ca045c0010122022c0478007060e00bc3ef8367008e1e144f78921124e2ed45c18ae90f5a0f6412c8191037a44f42268bc705d241a413281ed112a025e32b912e811f000418387df008e27bc0598603012d022e000802f000e0d9c2d9901b0f2a10a484e856f16d20f2a017c0010fbe001c1b3802f1a0616d40e2804900e704c408084fd05fe01cc242402f800e0d9c044801906f6281200cc00101120c1c3ef85ad1bde014c0179069227a47345e38019037a39dc1034089800216d40e2879500e739dc84e403580022c242858777060e26d409986db127a4b2417086fd07c61d3c135402580020e445cd40218b6608a200bc07305a6279c0d84007802e08a400b809d01121e1c48f8007006a00843bf85ad004900d60008017013a1e1c48f923f0069022600b8229002e02740038787123e0cac0448b9903ca10643bf80248113000400b8787123e02742d98035811e093a00bc089006a1e244908b8301ae001c00b8089007e022c3c48ba9006a02dc070408b8112022c3c48921170600d406b408b802e022400380350dca320c8c087f3133102260008035002e001c35180e31d06019c06f8089186200043d683d90b0e107427040898002001c00b8e830d46038c03380df02ba02d401a86e50e862c2469091f10f12248448f892911062cb45d690a309c203bc4a5888507b2022c3778089170607a205ac001000e005c35180e3007e3a0c03380df0b0e12cc3c48921170602bc106832119f636ea057c14d08e1029691f8000811f030c052408d800202bc5ee81c30fbe10443518f3d011a018402480bd011e10ac00782ff090210a45b48450815f1a8c31e80ae806b017c000878712422e0c01a8007002e018401f844f016a02e455e87ad0fbe17a42f383d9150229a44b18a47143a031c1f488a703d228143498393038a38cc3e240b98002001c00b803f016a1e1c5d486a3006a3cf433c86e50ac2060405b80b907de29e205cc00100c21a8c31e85c10e7902de29687a91502258c52391790dde0c5406440b580021e1c4908b83002e001c35180351e7a0184024803f016a1eb41ec87df011a02f411f808f0ac22f740e186210c4e17bc3ab89f0811b0184351863d0bfe247405c808d0a0205345ee40b5806a001c00b86a30c7a1b94057c66f23020236351863d0cde038c3ef85610c0606f405b8ed900cd018600086a30c7a155c3398213011a322c5ee40358002001c00b8e83213a1a8c071806701be0c842d7863d006a161c74f84b321b23b6a01ac0011d06427435180e300ce)))) (q (q (ReplayFast.packedGroup 6 0x249c574911700431e2c4908bb511722e0c44a80a9000e0ebc55e8eef02da43840b88106803f007c010816f00061e1448f8a0509c629e2010c01f0016000c03a88cf0f0e24844938bb515d222e40518021157a30ec1548a59016a29f2051c245000d01d63c2892117ee001c005801f00ae01d4490892712522e0c5748bad0f561ebc37282a90016007c001818d140a028c0098a7d14fe287453481811d1601047b4882680eb001c02b844f0006179c2f48963140a004c53e8a7f143a1e1c4908a69176a02da02cc6fd023d007e003801f00b2002c03a86b90006233c3c3891f017206844908bb511722cb44938ae917fa034455e8c3b05520fd45c18003015a025c295852719c50346003801f00b2002c03a86b90006233c3c3891f017206844908bb511722cb45c185e7015b3f7412b8f5d02be2a2204bc9f5159d01d605d80750eb603bc04b812480b3007c003800b017616b40968d39047a3b342bf80770c9a0c941468eeb00b23a1a04bcff301f10136056804c803f002c04b800700d602ec0ee898701a2003c76187df031a028c0bd8aeb0dfe007a068c087027a111438340978b5a025a05bcdff00bd013606d804c812f001c2bf858301a634e403b89bd051a04f4761407782d6019c1428498801701dc0058243000645144908bb5016d01de005806f905a001a028c051060e21d40e18d3900dd01ae221828b0299002e035800b01a2090c03b8895000604248a28abd1242249c48f8bb517062ba445c87ad02e2049c870816d0cae04740e581cf103222ec2b8814280ef1ae4035800b0486000c0b781a102124514490891f176a02e445c807680d701ac44a8007027e07b400580d10f0a24844938bb515d2025a053ca0b0a462a22035c0070176021c00481510242062400581dd130d002e06880030326065c44a800b005e04242d6806a805f22540018a9f224600bc053406b8f0e2484035857e801722540c9858b01a2090c00191450212248455e8bb51172049c5c187ad02e22ed432b816d21c2047422c800b039e22ca0cbc19301a2090c0018007048a45140848921157a2ed45c185e70bd21eb40cb8a9d14be3a2c4fa8fdd25bd065e55e85e90bce065c2518ea08327001c05d81928323001c05d80810dfa0642090c12102b5064e004813f01c216b402940d181521b9400180d10332064c08441a18f0a247c596819e8333000c0c8810881a3066405486b904861e1c490891f176a2cb445c80d1032602e40cf807780ee14f20cfc0031402148c52d41938152001c07f810b82a204fc0ad81dd021503463c38921176a22e4054800703321b940c880d114c210cc3e2871b0b5a0a5c0da816081a3001c054878701fe090c068892b048e02a435c8077086602647ed88a30b5a04b489340d1800e02a43c3892715d2248437280bb14be3a2c379862b030e209c0ae85e900ce30ec1ec85ad1d9a014c0688007017601240c987730a920a3403e84af0a1214343fb84a08323001c07f80030176021c004830702a202040ad819103123bac25785090482119430b804702d226341354199815205be058800682af02ec0b7815680bf017c45340018f9e00020cbc05f0fb904460888000832b19dc000419386b6000207dc0fb000106461008000831f121c0004189845e00020c2c79f0001007e00f80008217042c000417d863a00020bcc4d1000105ce38b800082df0a24000416b95ce00020b4c191000105864c7800082b7164c0004159833200020abc4e10001054e2d9800082a3234c000414f8fa200020a6c59900010526244800082830c8400040918122000209fc195000104f60dc8000826f0d0400041338e06000203ec07d000104c65848000825f1fe4000412d9bde0002095c05f196904a66f88000824b2f6c000403d807a0002040c081000104860c48000823f20cc000411d80be16e208acd07000104369538000820f017c3d3410193ba000207fc1b7000103f68a7800081f30ef400040f3a13a0002077cfab000103ae7d6800081c3353400040df9322000206ecc25000103665d0800081af2fbc000405180a20002069c0df000103461a48000819f017c0fe40cd869e0002064c34b000102ee18f80008113101c000408787fe000202cc347000101261a2800080770854000403184120002015c21300010076102800080130e4400040038002001c18f8089010e012400e805900121a8c0158f3d00060004351863d063e021c5fd85b50efe247420a803b0b42033c39a82dd0f362f74018402b80020c7c06e8e831f561382004c00100b2001c18f8089010e007460f8787124e2ba401580bb03ba031c00486110be20f0a063c001063e18fc11e92a7192100ae00e8c1f0f0e247c384892715d229644b18a1d14d229fc71189f50bfa08ac83a8add0eda0c6401540bb800216d406e90cd017612d483240598002001c04480590c7a1a8c95280c71b76320c10680a5230202c423886d30605031e00086f917ba10240a780d906423ad202cc0070112016405281dd018e326400040c794fe1e144938ae9018729a453c9153226e1fb202cc001000e0c7c0448087003a029406187c50e364b1c31f8fc900b1030e60f8787124e2ba42c580070852392406192750c2207644e48959032619c2061c001063e1d6c75b8058810f00041cb82130f7a021a059c0010df2) (q (ReplayFast.packedGroup 6 0x252c01b8a7f140a28747ee91551c4641d45f4807913da2e4c3b6831901e20d644048a68806f000437c8179000e00ce11e810d0b5a04b42c180730076078a013c00102f2008c3c38927172a000c0038a61143228041228a571d1601040c385fd0456095414d8b6c8047000400380dd00460114013802f83ba04540b981370b0d009e000800701ba008c041804480471e1c0008007123e2cb4011802714fe00bc53c813902a900be000800701ba28742278787124e2e5402b8e8b14d201048aa85fd030e094a013c0010106001c06e800c8047001c06e8003140a020c006c1dd018d00163ef806b010e0024028400180020014114400b817605440b58080800b0004006800b000a000401782a300160034001824f04d20e343c38033004602844fa892717fa16b41f68bf117d22e8c01387250bde46f4260849080471aac1f68b990f8a079420c871b0efe158c3248160801b002c01980010006093c01180a1004e200448f8929165a2eb402587df000e021c06d8071001e44ac0d5816306e5002e0198001005e0a8c001824f058e002c0f2803704d21e1448f8709165a33ac00680a107da2fc407a90750fea2e8c01387250632130c15b400d800600041278033005e002c0f280370f0a247c596870904d20e3433c82a3058e090c1f68bf101ea1fd41b18725062e0c6401384c3001900de0008003049e00cc017800b03ca008c05e80a10f0e24a45d6891f165a03d422782a319da009c1fb804106a2046c19d816710724122019c02f0066000407b4033806e0004112802f0006093c01980a106de2ba449388008067001c00180bb001204fc0708053004e00cc09d8418806f0004017837d006e2fc4134404f810e00540a8816901ce0ed430b4037800200bc1be82250226000c01b80a1017a08ac7e94037800e021c000802f06fa02ec00481510102032403e850717121772017c0030002093c00380bb02de00bc56d803303ca324c291402f800200bc01b404b8a46079201bc003049e09a41c6816f028e001c2d683ed0afe04b43e28d390e360a5c03b402f800200bc0038003017a05bc1278787123e2cb4291804d03c900be00380ff0322042a00fcfc9003e056c0698d38802f05ec13940158176232c04585de802702ec043800902a20204090812f02d606242be85070a7612842aa85dc801700b400340018026005405480010f0a3bbc4908bb5170634343db81710016179c52c83f31502087c140400b802a02a404e8001802a02a4009800b0cf2000c00383af002e233c3c38abd1242247c5da8b831a1a1eb40b8804b0bce000401b8a1914be00bc53140018016001c05d80011d99012e00a80a90026000c00b88cf0f0e24845c187ad07b22af4005800701760eb406480c10002025200bc0150152004c00586790006005c02380210f0a248448f8eef176a2e0c5968d0d0f6e17a42f3819f006f0fcc140821f082e2a32010c6ab0efe16b4725812d02c2014c11a86491842099c405874b0e9a187200bc00b0d56005405480130006001c0168785081a0424777892113a22af45da80bf0bde17742ef8e5509761a6c0738237076a003a00ac013001619e400186b900421e14490892712522e0c5ca8bfd175a0054467894b02de281453e8a1d14b23d744fa8a690082093401b87ab0f5a179c15d833710762084095845308ae1f1400b86c0806f1bc40208055066e22dc410853f0256194c80584550ba90086003800b0c8a1cb47e48013000600541d6805900060eb400380bb0db60a5c0a4821900fa14240754015802605bc00380bb00162b6c35c86790006090c08491451242247c4948bb517062eb429e84171296296c5358f5d0866012c04c87d310921db418b831918d2033c4444013800e0ebc22780150f0a24845da8b83002602a43db8eef1a1a05c403780210bce29f4540802f1439008600a80130152027200dc2870299004e00580150f0a247c33c80070d72004c08180b08027006c005872d000600543c28927172a24845c1844f000e015c534801312c6281450e80210dca34e477787ab02ba179c1fd805e80431914043805d052e00da00dc06f002b001c043844f001602ec1d780210152008c00d87851dde24845da8b831a1a1edc0b880970bce041c14a807501820334064815b1fe61f7c04380bb0222013c0a689d1002a110c23582f1072901d605480031dde001c1d7878512422ed46868b830f6e05c42f38107054a247c59680751faa029a04bc007010e02ec04a80c1019a161c7f98e3b029a1774221808a812b000c3c28921176a343404a401b80161f7c01180a9000e021c00185ad01b601c4681800f0f0e44ac490892903562ed45d68ecd003603045078a2706e629ca04ac075012a46fa03ac0031d3900be0fb8106805b1dfc05d81150002063c32380e70935008e0038087007a1f7c0ac4021800e021c00586450e5a3f2400f86fd1a72047c069815b021e1b5c139846f02f5007e7e480fb052e185c0ad80d30189002e016801f112a02a4005800300ea233c01780210f162af456a87e31242249c2f385e907e6008c5748281012e087c55240458006004c11d8a7e805b007c44a80a90016000c03a88cf0f162484016889501522a7454f9123008a3202016c003000e02ec1d6802c8043002c00188cf0042297a03ac01f0016000c2278d030f16) (ReplayFast.packedGroup 6 0x3f541d186450e5a005c00f4013800a00f40ac400b800a002405280710b5a036c30b800f0016006c0b0400b89ae04148814007804a0004002836b0012021c3ef80a503ce066c034802d03aa002c234840d002a0eac4e8800706ee01040098773003200840f68ff300621cec0a6806705da185c2b785370a06180434885648043103400387df000a035c8e88601085617742368503156500662068007010e00543ef80bb01ce0ed430b800f079e44ac13e80670056184c0b54013822a053c011400b807a004a004c001004a011405281e7033613ec00583ab00120e9c1f0842f071202ac00c8365128621dc5c1888313d23d745cb8cf117321bc40b2854e8033000401283a7085e0f84002877f0b5a37645c1888313d21b341d986e50e5a09bc01c40098002002c1d584fb014a079c0cd800506d60104055843906ee00441b280f515be048c4768877001203b40608bb50746161c251899480230014052877f0b5a063c0b086471019002e000802509f602940f3800500160e9c217801106ca250c43b8b830d9a2e640744011800a02940238020801700143558307007a1f7c81f87690ade023a004c001000a1b94036872d01c90016000821d0002002401480110c1e00140058019004e02ec01b8089007603e2014c00100320014004802906ca17c4605800106ca2e7c0be40298032001401386f900650066000821d000213ec01486d90017000400481c7001600641b2871f074500a600084fb0012004400c83a7085e1cfc0008011003200140bc86f90c7e1c6c2d68037025a00ec3888131055e03e200cc001000a00240e3800b06ca15c4000836b02f20eac052830903cd002e041800480130064002800b001200ba005c0010f1e0004005871b08c5002e002800903ba0352004c001001600a4000800b074e13ec00480250002002c1d384fb085e0f84002863f0df205e41d580ab08921b843e2400b8002001404883ab038e002c02b83a300da00442ff825e8017000427d8781000213ec56380050df218fc02d871b0db6144426f85ff0136032c08b85de800b0004005804b000a071c00083651eea00040cd83a7004a013c7ae87270e5200d43d587af07ea013201ac025008a17a42f382bb0069013e0008365126e230c7ab836a806b000401a8364809b0004012804506ca015401acceb0a49002e000821d000200141d3804f006a002c05d85ad025a2fc438d8011137a01340a4807d0c963f22027c001001600140e3801908261c1407f804d8b5a04b42bf8d3900ce14c47d780768097000400580050053104c0144035814a0062014c001038e02c4382400b800208740008045004a002c00283a709f602940f3842f07c2071c0cd862b015604242fe8999118a17dc2fa852500aa17a40d786bc8017000400283a709f6002449185ef0406024a004c0010da90016000821d0002071c0148009000a0eac0a981e700160d942b8830906d5002e0008025038e066c1d5804d0b5a0e8c65888ef176a09444d040058002071c00283a3043a000400585ad0b7a0daa004c0090033000410e4009800200a400483650be215c40a981c7033618ac03d40098002054c0f384fb0fbe071c0cd862b0b5a02ac096843900120eac115899f10f62e545748cb115760e8c38d8d3906d6063424e82ed0ec1002600480188053000410e80010fbe071c0a9805b03ce0d9401480b1009e0e8c0368011075608ac65888ef11ee23ec43f819d030609bc214814c8053000402d8153038e13ec0558029074639ec00080450746079c1b280f50336071c2fc85fb06d60cb41e488f70ae615d443f8175206d00a6000805b03ba02ac1b2815303ce071c0cd862b01be0dac0238f99075600240148777006a018c37e808e8053000400484fb0336020426f86fd005201fc042813507b2238c4408cf0808b00041d44025800209d2011c64701cd003605d88cb01b22e942ef400783860512001c0d3026e2f740944001801a000400380030211001e003800301ba340a006c023004a000402c800c804b0094011c00d000e02ec00080230f0e247c5968d2100a10096000800d000e02ec01280870d463a0c071806701a6033402284730cda161a011c053001a000402580590002001c05d8d210f0e24a45d686791256091c48f8b2d0e121a8c52c805d092a008c0018a051c46343c3fa8bf11fc21dbc38d82211b4d008e0018a07004610cc42c405d8006283c546927501ea008c3e28fe105a61b0202cc003000e02ec35180271d06038c1d680ef00ce034c064405380a6012c006808d0001014e00680430001012e000800d000e012c02985cd0d4605e439681e11c4a02cc287869a80a70004006804b0c7a001c35186f90266034c0ab4051800629e42918a048097003400080070176009431e85cd0d461be439681e11c4a1f9436d869b176e2adc2ac404581763482015c5070bb9008e001800701761ecc0d683d901820612006c787124e2ba4006802b0046030c53f4023805600340118787124e2ba40008007004e012c0ee8001000e18442f785f10089012e545913f235d011608a900f0c821afa015c00d00460004001800724aa009c1d6802b006f16b409681e28057019401d80ea804f00ac358819511ea2f7406980fc801b00040038179001a00040bc80230f0e24a45d6891f0e12249c5748003004e))) (q (ReplayFast.packedGroup 3 0xc030804301e60eac0a080a5006e070c0f383650b0e05fc09184b3029613ea003c001000e002420980110e7d00260128001000e0e9c00480bb014a079c0cd80b103160e8c084841306ca03d41b5804700160eac1d68041020220a443b88a5118204641b1907518ce0d44675809f044e11e2005c005081a2744007800b003a12ec8e88e550abe1772005c0010826002c073800c801f001435583b5001e0bf411b825b04ce327c02483d4801703bc3e385ef00561afa003c0250002002405d80a503ce066c00287df010e0dac003800b06ca17c42b880f50ff623044648bb5105e004c1d583770082046406080cd03da) (q (ReplayFast.packedGroup 1 0xdc1b2800300121ab2001c005000e3a0c35180e300ce000c2c384b3001602bc0bb81408017001400380b1007d00260008005000e3a0c35180e300ce) (ReplayFast.packedGroup 0 0x821d0002001c00286a301c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455914 : (runProg 6 (evenMask 217) (s2455914,get4 s2455914 0) p2455914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h110 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455914 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z870,Z4019,Z870,Z870⟩,Z1509,(R u112 Z2410 112)⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,(R Z4118 u42 42),Z1035,Z1035⟩,Z1637,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z507,Z3811,Z507,Z507⟩,Z1200,(R Z1876 u5 5),Z2784⟩,⟨⟨Z686,Z3936,Z686,Z686⟩,Z1388,(R (R Z2165 u105 105) u110 110),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4039,Z898,Z898⟩,Z1530,(R u112 (R Z2484 u110 110) 112)⟩,⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1687 u105 105),Z2646⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,(R u121 Z1251 121),(R u6 Z1915 6),Z2819⟩,⟨⟨(R u71 Z727 71),(R Z3956 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2214,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z161,Z3479,Z161,Z161⟩,⟨(R Z950 u91 91),Z4061,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 (R u27 Z1553 27) 63),(R u121 Z2522 121)⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,Z1110,Z1746,Z2707⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,(R u7 Z1967 7),(R u120 Z2888 120)⟩,⟨⟨(R u112 Z778 112),Z3976,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1459,(R Z2273 u100 100),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4096,Z995,Z995⟩,(R Z1613 u64 64),Z2571⟩,⟨⟨Z468,Z3763,Z468,Z468⟩,(R u71 Z1150 71),(R Z1797 u100 100),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z638 6),(R Z3916 u100 100),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2003 71),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,(R (R Z2326 u110 110) u125 125),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z4023,Z876,Z876⟩,Z1513,Z2419⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3598,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4125,Z1043,Z1043⟩,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z525 u91 91),Z3823,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1210,Z1884,Z2788⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R (R Z2169 u110 110) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4045,Z905,Z905⟩,Z1534,Z2488⟩,⟨⟨(R u1 Z382 1),Z3658,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,(R u120 Z2678 120)⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,Z1269,(R u6 Z1923 6),(R u63 Z2824 63)⟩,⟨⟨Z735,Z3960,Z735,Z735⟩,(R Z1424 u91 91),(R Z2220 u105 105),Z3178⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3495,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z957,Z4080,Z957,Z957⟩,(R (R Z1583 u91 91) u127 127),(R u121 Z2529 121)⟩,⟨⟨(R Z446 u42 42),Z3724,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u7 Z1120 7),Z1752,(R Z2725 u61 61)⟩,⟨⟨Z610,Z3901,Z610,Z610⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R u120 Z2892 120)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,Z1466,Z2280,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3563,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,(R (R Z4102 u42 42) u100 100),Z1001,Z1001⟩,Z1617,Z2580⟩,⟨⟨Z473,Z3780,Z473,Z473⟩,(R u71 Z1156 71),(R Z1822 u52 52),Z2759⟩,⟨⟨(R u6 Z647 6),Z3920,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1376 27),(R (R Z2035 u48 48) u56 56),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z837 65),Z4002,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2339,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4029,Z884,Z884⟩,Z1519,(R u112 Z2467 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4130,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2628⟩,⟨⟨Z529,Z3833,Z529,Z529⟩,(R u57 Z1225 57),Z1892,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,Z2185,Z3086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R Z4051 u100 100),Z921,Z921⟩,(R u27 Z1539 27),(R u57 Z2497 57)⟩,⟨⟨Z391,Z3668,Z391,Z391⟩,(R u70 Z1093 70),Z1725,(R u120 Z2686 120)⟩,⟨⟨Z578,Z3873,Z578,Z578⟩,(R Z1291 u58 58),(R u70 Z1938 70),(R u120 Z2836 120)⟩,⟨⟨(R Z761 u48 48),Z3966,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1430,Z2253,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3508,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z4085,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1589,Z2548⟩,⟨⟨Z451,Z3743,Z451,Z451⟩,(R u7 Z1127 7),Z1772,Z2733⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z802 1),Z3988,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R Z2297 u61 61),Z3303⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3569,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,(R Z4107 u100 100),Z1019,Z1019⟩,Z1621,(R Z2589 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3787,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1174,Z1852,Z2770⟩,⟨⟨(R u6 Z653 6),Z3926,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1380 27),(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z849,Z4006,Z849,Z849⟩,Z1494,(R u63 Z2394 63),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3401,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4035,Z894,Z894⟩,Z1525,(R u112 Z2471 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3621,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2642⟩,⟨⟨(R Z551 u44 44),Z3840,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R Z1904 u69 69),Z2804⟩,⟨⟨(R u71 Z720 71),Z3952,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R (R Z2194 u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4056,Z937,Z937⟩,(R u63 (R u27 Z1547 27) 63),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3692,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1100 70),(R Z1742 u100 100),Z2700⟩,⟨⟨Z590,Z3877,Z590,Z590⟩,(R Z1295 u58 58),(R u70 Z1950 70),Z2845⟩,⟨⟨Z771,Z3970,Z771,Z771⟩,(R Z1453 u61 61),(R u112 Z2261 112),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,(R Z4091 u42 42),Z981,Z981⟩,Z1608,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,(R u71 Z1142 71),Z1789,Z2745⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u71 Z1997 71),(R u120 Z2902 120)⟩,⟨⟨Z814,(R Z3992 u100 100),Z814,Z814⟩,Z1481,(R Z2302 u61 61),(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3575,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),(R Z4113 u42 42),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,Z2594⟩,⟨⟨(R u27 Z493 27),Z3801,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u120 Z1193 120),Z1866,(R u120 Z2780 120)⟩,⟨⟨(R u70 Z670 70),Z3930,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1384 27),(R u57 Z2083 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z860,Z4012,Z860,Z860⟩,Z1500,(R u63 Z2399 63),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,(R Z4020 u100 100),Z872,Z872⟩,Z1510,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,(R Z4120 u42 42),Z1037,Z1037⟩,Z1638,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,(R u120 Z1202 120),Z1880,Z2785⟩,⟨⟨(R u7 Z688 7),Z3939,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4041,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1531,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R u1 Z376 1),Z3652,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u120 Z2674 120)⟩,⟨⟨Z564,Z3860,Z564,Z564⟩,(R u121 Z1252 121),(R u6 Z1918 6),(R u63 Z2820 63)⟩,⟨⟨(R u71 Z729 71),(R Z3957 u42 42),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,(R Z2217 u105 105),(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨Z951,Z4077,Z951,Z951⟩,Z1562,(R u121 Z2523 121)⟩,⟨⟨Z424,Z3719,Z424,Z424⟩,(R u7 Z1113 7),Z1748,Z2713⟩,⟨⟨(R Z604 u5 5),Z3897,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1307,(R u7 Z1968 7),(R u120 Z2889 120)⟩,⟨⟨(R u112 Z781 112),Z3979,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1460,Z2276,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4097,Z998,Z998⟩,Z1614,Z2573⟩,⟨⟨Z469,Z3775,Z469,Z469⟩,(R u71 Z1152 71),Z1803,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z641 6),(R Z3917 u42 42),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2004 71),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4025,Z878,Z878⟩,Z1514,Z2421⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨Z1045,Z4126,Z1045,Z1045⟩,(R u1 Z1647 1),(R Z2620 u59 59)⟩,⟨⟨(R Z526 u91 91),Z3824,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1216,Z1886,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z700 7),Z3943,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1393,Z2170,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3436,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4046,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1535 27),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z383 1),Z3660,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u42 42),(R u120 Z2680 120)⟩,⟨⟨Z575,Z3864,Z575,Z575⟩,Z1274,(R u6 Z1924 6),(R Z2829 u56 56)⟩,⟨⟨Z739,Z3961,Z739,Z739⟩,(R Z1425 u91 91),(R Z2222 u105 105),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4081,Z963,Z963⟩,(R (R Z1585 u91 91) u127 127),(R u121 Z2531 121)⟩,⟨⟨(R Z447 u42 42),Z3733,(R Z447 u42 42),(R Z447 u42 42)⟩,(R u7 Z1122 7),Z1754,(R Z2726 u61 61)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R u120 Z2894 120)⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2281,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3564,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,(R Z4103 u100 100),Z1002,Z1002⟩,Z1618,Z2583⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1158,(R (R Z1823 u44 44) u52 52),Z2760⟩,⟨⟨(R u6 Z648 6),Z3921,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1377 27),(R u120 Z2040 120),(R u57 Z2926 57)⟩,⟨⟨Z840,Z4003,Z840,Z840⟩,Z1491,(R (R Z2351 u42 42) u48 48),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z4030,Z886,Z886⟩,Z1520,(R u112 Z2468 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4133,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1658 1),Z2629⟩,⟨⟨Z532,Z3835,Z532,Z532⟩,(R u57 Z1226 57),Z1895,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,Z2188,Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,(R Z4052 u42 42),Z925,Z925⟩,(R u63 (R u27 Z1541 27) 63),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3680,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1727,Z2688⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,(R Z1292 u58 58),(R u70 Z1941 70),(R u120 Z2838 120)⟩,⟨⟨(R Z763 u48 48),Z3967,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1450 u61 61),(R u112 Z2255 112),Z3199⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3509,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z975 u52 52),Z4087,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1590,Z2560⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u7 Z1129 7),Z1783,Z2736⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,(R u27 Z1327 27),(R u71 Z1991 71),(R u120 Z2898 120)⟩,⟨⟨(R u1 Z804 1),Z3989,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R Z2299 u61 61),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,(R Z4108 u100 100),Z1022,Z1022⟩,Z1622,(R Z2591 u122 122)⟩,⟨⟨Z481,Z3789,Z481,Z481⟩,(R Z1186 u56 56),Z1857,Z2771⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1381 27),(R u57 Z2078 57),(R u121 Z2936 121)⟩,⟨⟨Z854,Z4009,Z854,Z854⟩,Z1496,Z2395,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3403,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,(R Z4036 u100 100),Z895,Z895⟩,Z1526,(R u112 Z2479 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4138,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2643⟩,⟨⟨(R Z552 u44 44),Z3841,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1234 57),Z1905,Z2806⟩,⟨⟨(R u71 Z721 71),Z3953,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R (R Z2195 u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z4057,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 Z1549 63),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z408 65),Z3696,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1102 70),(R Z1743 u100 100),Z2701⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,Z1296,(R Z1952 u110 110),(R Z2858 u127 127)⟩,⟨⟨(R u112 Z772 112),Z3973,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1454 u61 61),(R u112 Z2262 112),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4092,Z986,Z986⟩,(R Z1609 u64 64),(R Z2566 u58 58)⟩,⟨⟨Z460,Z3755,Z460,Z460⟩,(R u71 Z1144 71),(R Z1794 u100 100),(R Z2747 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3913,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R u71 Z1999 71),(R u120 Z2903 120)⟩,⟨⟨(R u65 Z821 65),(R Z3993 u42 42),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,Z2317,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3577,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,(R Z4114 u42 42),Z1031,Z1031⟩,Z1634,Z2607⟩,⟨⟨Z496,Z3803,Z496,Z496⟩,Z1194,Z1869,(R u120 Z2781 120)⟩,⟨⟨(R u70 Z673 70),Z3933,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1385 27),(R Z2086 u42 42),(R u121 Z3027 121)⟩,⟨⟨Z863,Z4015,Z863,Z863⟩,Z1502,(R u63 Z2401 63),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,(R Z4021 u42 42),Z873,Z873⟩,Z1511,(R u112 Z2413 112)⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,(R Z4121 u42 42),Z1039,Z1039⟩,Z1639,(R Z2617 u52 52)⟩,⟨⟨(R Z521 u91 91),Z3817,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1204 120),Z1881,Z2786⟩,⟨⟨(R u7 Z691 7),Z3940,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3425,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4042,Z902,Z902⟩,Z1532,(R u112 Z2486 112)⟩,⟨⟨(R u1 Z377 1),Z3653,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2675⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,(R u121 Z1260 121),(R u6 Z1920 6),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z730 71),(R Z3958 u42 42),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1422 u91 91),(R Z2218 u105 105),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨Z952,(R Z4078 u100 100),Z952,Z952⟩,Z1563,(R u121 Z2525 121)⟩,⟨⟨Z433,Z3721,Z433,Z433⟩,(R u7 Z1116 7),Z1749,(R Z2721 u61 61)⟩,⟨⟨Z607,Z3899,Z607,Z607⟩,Z1309,(R u7 Z1973 7),(R u120 Z2890 120)⟩,⟨⟨(R u112 Z784 112),Z3980,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1462,Z2277,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4099,Z999,Z999⟩,Z1615,Z2577⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,(R u71 Z1153 71),(R (R Z1820 u44 44) u52 52),Z2753⟩,⟨⟨(R u6 Z642 6),(R Z3918 u42 42),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),Z2005,(R u120 Z2909 120)⟩,⟨⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4026,Z880,Z880⟩,Z1517,(R Z2434 u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3613,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4127,Z1048,Z1048⟩,(R u1 Z1649 1),Z2623⟩,⟨⟨Z527,Z3825,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),Z1889,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1394,Z2181,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z4049,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1537,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1718 u42 42),Z2682⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1280,(R u6 Z1925 6),(R u120 Z2833 120)⟩,⟨⟨Z745,Z3962,Z745,Z745⟩,(R Z1426 u91 91),(R u112 Z2250 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z4083,Z972,Z972⟩,(R (R Z1586 u91 91) u127 127),(R u121 Z2532 121)⟩,⟨⟨Z448,Z3735,Z448,Z448⟩,(R u7 Z1124 7),Z1760,Z2729⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R u120 Z2895 120)⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2283,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3566,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,(R Z4104 u100 100),Z1003,Z1003⟩,Z1619,Z2586⟩,⟨⟨(R u27 Z477 27),Z3784,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1163,(R (R Z1824 u44 44) u52 52),Z2761⟩,⟨⟨(R u6 Z650 6),Z3922,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1378 27),(R u120 (R u112 Z2045 112) 120),(R u57 Z2927 57)⟩,⟨⟨Z845,Z4004,Z845,Z845⟩,Z1492,(R (R Z2355 u42 42) u48 48),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z4032,Z889,Z889⟩,Z1522,(R u112 Z2469 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4134,Z1057,Z1057⟩,Z1661,Z2639⟩,⟨⟨Z538,Z3837,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),(R Z1900 u69 69),Z2796⟩,⟨⟨(R u71 Z714 71),Z3948,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R (R Z2191 u44 44) u59 59),Z3088⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4053,Z928,Z928⟩,(R u63 Z1543 63),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3689,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),Z1736,(R u120 Z2691 120)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,(R Z1293 u58 58),(R u70 Z1944 70),(R u120 Z2839 120)⟩,⟨⟨Z766,Z3968,Z766,Z766⟩,(R Z1451 u61 61),(R u112 Z2256 112),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z4088,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1595,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z454,Z3749,Z454,Z454⟩,(R u7 Z1130 7),Z1784,Z2739⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R u27 Z1330 27),(R u71 Z1993 71),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z806 1),Z3990,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R Z2300 u61 61),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),(R Z4110 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R Z2592 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3791,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1187 u56 56),Z1860,(R Z2776 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1382 27),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z856,Z4010,Z856,Z856⟩,Z1497,(R u63 Z2396 63),Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z896,(R Z4037 u42 42),Z896,Z896⟩,Z1528,(R u112 (R Z2482 u110 110) 112)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2644⟩,⟨⟨(R Z553 u44 44),Z3854,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1235 57),(R u6 Z1912 6),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z723 71),Z3954,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R Z2196 u59 59),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z4058,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u63 Z1550 63),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3703,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1103 70),Z1744,Z2703⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,Z1297,Z1958,(R u120 Z2886 120)⟩,⟨⟨(R u112 Z775 112),Z3974,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1456,Z2265,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4093,Z990,Z990⟩,(R Z1610 u64 64),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,(R u71 Z1146 71),(R Z1795 u100 100),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3914,Z633,Z633⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2000 71),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z824 65),(R Z3994 u42 42),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,(R Z4116 u42 42),Z1032,Z1032⟩,Z1635,Z2610⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,(R u120 Z1196 120),(R Z1874 u5 5),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,Z2158,(R u121 Z3028 121)⟩,⟨⟨Z866,Z4016,Z866,Z866⟩,Z1505,(R Z2404 u48 48),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4022,Z875,Z875⟩,Z1512,(R u112 Z2415 112)⟩,⟨⟨(R u71 Z313 71),Z3596,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,Z1640,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z524 u91 91),Z3818,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u120 Z1207 120),Z1883,Z2787⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3432,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4043,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1533,(R u112 (R Z2487 u110 110) 112)⟩,⟨⟨(R u1 Z379 1),Z3656,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4155,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2677⟩,⟨⟨Z569,Z3862,Z569,Z569⟩,(R u121 Z1261 121),(R u6 Z1921 6),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z732 71),Z3959,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1423 u91 91),(R Z2219 u105 105),Z3158⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3491,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z954,(R Z4079 u42 42),Z954,Z954⟩,(R (R Z1582 u91 91) u127 127),(R u121 Z2528 121)⟩,⟨⟨(R Z443 u42 42),Z3722,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u7 Z1118 7),Z1751,(R Z2722 u61 61)⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1312,(R u7 Z1974 7),(R u120 Z2891 120)⟩,⟨⟨Z786,Z3981,Z786,Z786⟩,Z1465,Z2278,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3550,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4100,Z1000,Z1000⟩,Z1616,Z2579⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,(R u71 Z1155 71),(R Z1821 u44 44),Z2758⟩,⟨⟨(R u6 Z644 6),Z3919,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2011,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z835 65),Z4001,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2337,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4027,Z882,Z882⟩,Z1518,(R u112 Z2466 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4129,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2625⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,(R u57 Z1223 57),Z1890,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2183,Z3083⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨(R u27 Z916 27),Z4050,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1538 63),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4165,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R u120 Z2684 120)⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1286,(R u70 Z1935 70),(R u120 Z2835 120)⟩,⟨⟨Z751,Z3965,Z751,Z751⟩,Z1428,Z2252,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3505,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z4084,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1587,Z2541⟩,⟨⟨Z450,Z3737,Z450,Z450⟩,(R u7 Z1126 7),Z1763,Z2730⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,(R Z1320 u122 122),Z1979,(R u120 Z2896 120)⟩,⟨⟨(R u1 Z800 1),Z3987,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),Z2289,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3568,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,(R Z4106 u100 100),Z1004,Z1004⟩,Z1620,(R Z2588 u122 122)⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,Z1168,(R (R Z1825 u44 44) u52 52),Z2762⟩,⟨⟨(R u6 Z651 6),Z3925,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1379 27),(R u120 (R u112 Z2051 112) 120),(R u57 Z2928 57)⟩,⟨⟨Z847,Z4005,Z847,Z847⟩,Z1493,Z2382,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z4034,Z892,Z892⟩,Z1523,(R u112 Z2470 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4135,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2641⟩,⟨⟨(R Z550 u44 44),Z3839,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R Z1901 u69 69),Z2797⟩,⟨⟨(R u71 Z717 71),Z3951,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R (R Z2193 u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4054,Z931,Z931⟩,(R u63 Z1544 63),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z402 65),Z3690,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1099 70),(R Z1741 u100 100),(R Z2697 u100 100)⟩,⟨⟨Z583,Z3876,Z583,Z583⟩,(R Z1294 u58 58),(R u70 Z1947 70),Z2844⟩,⟨⟨(R u112 Z769 112),Z3969,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1452 u61 61),Z2259,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),(R Z4090 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1601,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z457,Z3750,Z457,Z457⟩,(R u71 Z1139 71),Z1786,Z2742⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,(R u27 Z1334 27),(R u71 Z1994 71),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z809 1),(R Z3991 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1480 u125 125),(R Z2301 u61 61),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3574,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R Z4111 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,(R Z2593 u122 122)⟩,⟨⟨(R u27 Z490 27),Z3792,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1191,Z1863,(R Z2777 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3929,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1383 27),(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨Z858,Z4011,Z858,Z858⟩,Z1499,(R u63 Z2398 63),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z4038,Z897,Z897⟩,Z1529,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),Z2645⟩,⟨⟨Z554,Z3858,Z554,Z554⟩,(R u121 Z1249 121),(R u6 Z1914 6),Z2818⟩,⟨⟨(R u71 Z726 71),(R Z3955 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2202,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z4060,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u63 (R u27 Z1552 27) 63),(R u121 Z2519 121)⟩,⟨⟨(R Z417 u105 105),Z3716,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1105,(R Z1745 u100 100),Z2704⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,(R u7 Z1965 7),(R u120 Z2887 120)⟩,⟨⟨Z777,Z3975,Z777,Z777⟩,Z1457,(R u112 Z2268 112),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4095,Z992,Z992⟩,(R Z1612 u64 64),Z2570⟩,⟨⟨Z466,Z3757,Z466,Z466⟩,(R u71 Z1148 71),(R Z1796 u100 100),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),(R Z3915 u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2002 71),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z826 65),Z3995,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1484,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u120 (R u112 Z3310 112) 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,(R Z4117 u42 42),Z1034,Z1034⟩,Z1636,Z2613⟩,⟨⟨Z504,Z3806,Z504,Z504⟩,(R u120 Z1198 120),(R Z1875 u5 5),(R u120 Z2783 120)⟩,⟨⟨(R Z682 u110 110),Z3935,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1387,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z868,Z4018,Z868,Z868⟩,Z1508,(R u112 Z2409 112),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455914 ok2455914)
